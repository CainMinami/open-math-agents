import OMAStatements.S_mo_164812_c2

/-!
# The Hilbert midpoint set of two balls can be larger than the balls

The answer to the question is **no**, already for the Hilbert geometry of a triangle.

Proof sketch.
1. Take `K = {p ∈ ℝ² : p₀ ≥ 0, p₁ ≥ 0, p₀ + p₁ ≤ 1}` with barycentric coordinates
   `(p₀, p₁, p₂ = 1 - p₀ - p₁)`, and the coordinates `u(p) = (log(p₀/p₂), log(p₁/p₂))`, which map
   the interior bijectively onto `ℝ²`. For distinct interior points `x`, `y` put `ρₖ = yₖ / xₖ`.
   The line through `x`, `y` leaves `K` at `a = x + t_a (y - x)` with `t_a = -1/(max ρ - 1)` and at
   `b = x + t_b (y - x)` with `t_b = 1/(1 - min ρ)`, and the cross ratio of the source equals
   `max ρ / min ρ`. Hence the Hilbert distance is `d(x, y) = ½ N(u(x) - u(y))` with the hexagonal
   norm `N(w) = max(|w₀|, |w₁|, |w₀ - w₁|)` (the classical fact that the Hilbert geometry of a
   simplex is a normed plane; de la Harpe 1993, Foertsch–Karlsson 2005). The proof builds this
   metric as the metric induced by an isometric embedding into a sup-normed space (`instMetric`)
   and checks the cross-ratio formula (`isHilbert`).
2. Translations `tr v` (`u ↦ u + v`) are isometries. For a pair `(p, tr v p)` and `γ > 0`, the
   point `tr w p` with `exp wₖ = (1 + γ exp vₖ)/(1 + γ)` lies on the Euclidean segment from `p` to
   `tr v p` (`seg`); for suitable `γ` it is its Hilbert midpoint (`isMid`). Two instances
   (with `A = 16`):
   * `v1 = (log 256, log 16)`, `γ = 1/16`, `w1 = (log 16, log (32/17))`;
   * `v2 = (log 64, log 16)`, `γ = 1/8`, `w2 = (log 8, log (8/3))`.
3. Let `B₁` be the ball of radius `log 2` about the barycentre `c1` (in `u`-coordinates the open
   hexagon `N < log 4`) and `B₂ = tr v1 B₁`, the ball of radius `log 2` about `c2 = tr v1 c1`.
   The midpoints of the pairs `(p, tr v1 p)`, `p ∈ B₁`, form `tr w1 B₁`, an isometric copy of `B₁`.
   The midpoints of the pairs `(p, tr v2 p)` with `u(p)` in the box
   `(log 3.6, log 3.8) × (log 3.2, log 3.4)` (these `p` lie in `B₁`, and `tr v2 p` in `B₂`) form an
   open set `Wset` disjoint from `tr w1 B₁`: its second `u`-coordinate exceeds that of
   `tr w1 B₁` because `3.2 · (8/3) / (32/17) > 4`.
4. Measures. `u` is `2`-Lipschitz and its inverse `G` is `1`-Lipschitz, and `μH[2] = volume` on
   `Fin 2 → ℝ` (`hausdorffMeasure_pi_real`). So `μH[2] S ≤ volume (u S) ≤ 4 μH[2] S`, which gives
   `0 < ν = μH[2] B₁ < ∞`, and `μH[2] Wset > 0`. Translations preserve `μH[2]`, so
   `μH[2] B₂ = ν` and `μH[2] (tr w1 B₁) = ν`. Therefore
   `μH[2] ((B₁ + B₂)/2) ≥ μH[2] (tr w1 B₁) + μH[2] Wset > ν`.
The same construction works for closed balls (`closed_balls_fail_too`). Numerically, for two
far-apart balls of the triangle geometry the midpoint set has roughly 15% more measure than a ball;
the proof only needs the strict inequality.

Prior work: no answer to this question was found. The isometry of the Hilbert geometry of a
simplex with a normed space: P. de la Harpe, "On Hilbert's metric for simplices" (1993);
T. Foertsch and A. Karlsson, "Hilbert metrics and Minkowski norms", J. Geom. 83 (2005). The idea
of taking far-apart balls in the triangle geometry came from a screening note by another agent.
Proof: @mjkang-estrella with Claude Opus 5.5.
-/

open MeasureTheory

namespace OMA_mo_164812_c2_aux
open OMA.S_mo_164812_c2

noncomputable def bary (p : Point 2) : Fin 3 → ℝ := ![p 0, p 1, 1 - p 0 - p 1]

def K : Set (Point 2) := {p | ∀ k, 0 ≤ bary p k}

lemma bary_sum (p : Point 2) : bary p 0 + bary p 1 + bary p 2 = 1 := by
  simp [bary]

lemma bary_line (p q : Point 2) (t : ℝ) (k : Fin 3) :
    bary (p + t • (q - p)) k = bary p k + t * (bary q k - bary p k) := by
  fin_cases k <;> simp [bary]; ring

lemma bary_comb (p q : Point 2) (a b : ℝ) (hab : a + b = 1) (k : Fin 3) :
    bary (a • p + b • q) k = a * bary p k + b * bary q k := by
  fin_cases k <;> simp [bary]
  linear_combination -hab

lemma continuous_bary (k : Fin 3) : Continuous fun p : Point 2 => bary p k := by
  fin_cases k <;> simp [bary] <;> fun_prop

lemma isClosed_K : IsClosed K := by
  have : K = ⋂ k, {p : Point 2 | 0 ≤ bary p k} := by ext p; simp [K]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_bary k)

lemma convex_K : Convex ℝ K := by
  intro x hx y hy a b ha hb hab k
  rw [bary_comb x y a b hab k]
  have := hx k; have := hy k
  positivity

lemma isCompact_K : IsCompact K := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_K, (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, ?_⟩⟩
  intro p hp
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  simp [bary] at h0 h1 h2
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

lemma interior_K : interior K = {p | ∀ k, 0 < bary p k} := by
  apply Set.Subset.antisymm
  · intro p hp k
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
    -- test vector
    let v : Point 2 := match k with
      | 0 => EuclideanSpace.single 0 (-1)
      | 1 => EuclideanSpace.single 1 (-1)
      | 2 => EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by fin_cases k <;> simp [v]
    have hq : p + (ε / 2) • v ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    have := hq k
    fin_cases k <;> simp [v, bary] at this ⊢ <;> linarith
  · apply interior_maximal
    · intro p hp k; exact (hp k).le
    · have : {p : Point 2 | ∀ k, 0 < bary p k} = ⋂ k, {p : Point 2 | 0 < bary p k} := by
        ext p; simp
      rw [this]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_bary k)

lemma mem_frontier_K {p : Point 2} (hp : p ∈ K) (k : Fin 3) (hk : bary p k = 0) :
    p ∈ frontier K := by
  rw [isClosed_K.frontier_eq, interior_K]
  refine ⟨hp, fun h => ?_⟩
  have := h k; rw [hk] at this; exact lt_irrefl _ this



abbrev X := HilbertPoint K

lemma pos (p : X) (k : Fin 3) : 0 < bary p.pt k := by
  have := p.mem; rw [interior_K] at this; exact this k

lemma hp_ext {p q : X} (h : p.pt = q.pt) : p = q := by
  cases p; cases q; cases h; rfl

lemma pt_ext {p q : Point 2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

lemma bary_ext {p q : X} (h0 : bary p.pt 0 = bary q.pt 0) (h1 : bary p.pt 1 = bary q.pt 1) :
    p = q := hp_ext (pt_ext h0 h1)

noncomputable def ℓ (p : X) (k : Fin 3) : ℝ := Real.log (bary p.pt k)

noncomputable def u (p : X) : Fin 2 → ℝ := ![ℓ p 0 - ℓ p 2, ℓ p 1 - ℓ p 2]

noncomputable def mkPt (x y : ℝ) : Point 2 := !₂[x, y]

@[simp] lemma mkPt_0 (x y : ℝ) : mkPt x y 0 = x := by simp [mkPt]
@[simp] lemma mkPt_1 (x y : ℝ) : mkPt x y 1 = y := by simp [mkPt]

/-- normaliser -/
noncomputable def Z (w : Fin 2 → ℝ) : ℝ := Real.exp (w 0) + Real.exp (w 1) + 1

lemma Z_pos (w : Fin 2 → ℝ) : 0 < Z w := by unfold Z; positivity

lemma bary_mkG (w : Fin 2 → ℝ) :
    bary (mkPt (Real.exp (w 0) / Z w) (Real.exp (w 1) / Z w)) =
      ![Real.exp (w 0) / Z w, Real.exp (w 1) / Z w, 1 / Z w] := by
  have := Z_pos w
  ext k; fin_cases k <;> simp [bary]
  field_simp; unfold Z; ring

noncomputable def G (w : Fin 2 → ℝ) : X :=
  ⟨mkPt (Real.exp (w 0) / Z w) (Real.exp (w 1) / Z w), by
    rw [interior_K]; intro k; rw [bary_mkG]; have := Z_pos w
    fin_cases k <;> simp <;> positivity⟩

lemma bary_G (w : Fin 2 → ℝ) :
    bary (G w).pt = ![Real.exp (w 0) / Z w, Real.exp (w 1) / Z w, 1 / Z w] := bary_mkG w

lemma u_G (w : Fin 2 → ℝ) : u (G w) = w := by
  have := Z_pos w
  ext k; fin_cases k <;> simp [u, ℓ, bary_G] <;>
  · rw [Real.log_div (by positivity) this.ne']; simp

lemma exp_u (p : X) (k : Fin 2) : Real.exp (u p k) = bary p.pt k.castSucc / bary p.pt 2 := by
  have h0 := pos p 0; have h1 := pos p 1; have h2 := pos p 2
  fin_cases k <;> simp [u, ℓ, Real.exp_sub, Real.exp_log h0, Real.exp_log h1, Real.exp_log h2]

lemma G_u (p : X) : G (u p) = p := by
  have h0 := pos p 0; have h1 := pos p 1; have h2 := pos p 2
  have hs := bary_sum p.pt
  have e0 := exp_u p 0; have e1 := exp_u p 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at e0 e1
  have hZ : Z (u p) = 1 / bary p.pt 2 := by
    unfold Z; rw [e0, e1]; field_simp; linarith
  apply bary_ext
  · rw [bary_G]; simp; rw [e0, hZ]; field_simp
  · rw [bary_G]; simp; rw [e1, hZ]; field_simp

lemma u_injective : Function.Injective u := by
  intro p q h; rw [← G_u p, ← G_u q, h]


noncomputable def ext3 (w : Fin 2 → ℝ) : Fin 3 → ℝ := ![w 0, w 1, 0]

noncomputable def lin (w : Fin 2 → ℝ) : Fin 3 × Fin 3 → ℝ :=
  fun ij => (ext3 w ij.1 - ext3 w ij.2) / 2

lemma lin_sub (a b : Fin 2 → ℝ) : lin a - lin b = lin (a - b) := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [lin, ext3] <;> ring

lemma lin_injective : Function.Injective lin := by
  intro a b h
  have h0 := congrFun h (0, 2); have h1 := congrFun h (1, 2)
  simp [lin, ext3] at h0 h1
  ext k; fin_cases k <;> simp [h0, h1]

/-- the hexagonal norm (twice the Hilbert distance) -/
noncomputable def N (w : Fin 2 → ℝ) : ℝ := max (max |w 0| |w 1|) |w 0 - w 1|

lemma N_nonneg (w : Fin 2 → ℝ) : 0 ≤ N w := by
  unfold N; exact le_max_of_le_right (abs_nonneg _)

lemma abs_ext3_le (d : Fin 2 → ℝ) (i j : Fin 3) : |ext3 d i - ext3 d j| ≤ N d := by
  fin_cases i <;> fin_cases j <;> simp [ext3, N, abs_sub_comm, le_max_iff, N_nonneg]

lemma norm_lin (d : Fin 2 → ℝ) : ‖lin d‖ = N d / 2 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by have := N_nonneg d; positivity)).2 ?_
    rintro ⟨i, j⟩
    simp only [lin, Real.norm_eq_abs, abs_div, abs_two]
    have := abs_ext3_le d i j
    linarith
  · have h02 := norm_le_pi_norm (lin d) (0, 2)
    have h12 := norm_le_pi_norm (lin d) (1, 2)
    have h01 := norm_le_pi_norm (lin d) (0, 1)
    simp only [lin, ext3, Real.norm_eq_abs, abs_div, abs_two] at h02 h12 h01
    simp at h02 h12 h01
    unfold N
    apply div_le_of_le_mul₀ (by norm_num) (norm_nonneg _)
    rw [max_le_iff, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

noncomputable instance instMetric : MetricSpace X :=
  MetricSpace.induced (fun p => lin (u p)) (lin_injective.comp u_injective) inferInstance

lemma dist_eq (p q : X) : dist p q = N (u p - u q) / 2 := by
  change dist (lin (u p)) (lin (u q)) = _
  rw [dist_eq_norm, lin_sub, norm_lin]

lemma N_neg (w : Fin 2 → ℝ) : N (-w) = N w := by
  simp [N, abs_sub_comm]; congr 1; rw [← abs_neg]; ring_nf

lemma N_le (w : Fin 2 → ℝ) : N w ≤ 2 * ‖w‖ := by
  have h0 := norm_le_pi_norm w 0; have h1 := norm_le_pi_norm w 1
  simp only [Real.norm_eq_abs] at h0 h1
  unfold N
  rw [max_le_iff, max_le_iff]
  refine ⟨⟨by linarith [norm_nonneg w], by linarith [norm_nonneg w]⟩, ?_⟩
  calc |w 0 - w 1| ≤ |w 0| + |w 1| := abs_sub _ _
    _ ≤ 2 * ‖w‖ := by linarith

lemma norm_le_N (w : Fin 2 → ℝ) : ‖w‖ ≤ N w := by
  refine (pi_norm_le_iff_of_nonneg (N_nonneg w)).2 ?_
  intro k; fin_cases k <;> simp [N, le_max_iff]


lemma maxdiff (L : Fin 3 → ℝ) (i j : Fin 3) (hi : ∀ k, L k ≤ L i) (hj : ∀ k, L j ≤ L k) :
    max (max |L 0 - L 2| |L 1 - L 2|) |L 0 - L 1| = L i - L j := by
  apply le_antisymm
  · have b : ∀ a c : Fin 3, |L a - L c| ≤ L i - L j := fun a c => by
      rw [abs_sub_le_iff]; constructor <;> linarith [hi a, hi c, hj a, hj c]
    exact max_le (max_le (b 0 2) (b 1 2)) (b 0 1)
  · set M := max (max |L 0 - L 2| |L 1 - L 2|) |L 0 - L 1|
    have m1 : |L 0 - L 2| ≤ M := le_max_of_le_left (le_max_left _ _)
    have m2 : |L 1 - L 2| ≤ M := le_max_of_le_left (le_max_right _ _)
    have m3 : |L 0 - L 1| ≤ M := le_max_right _ _
    have a1 := le_abs_self (L 0 - L 2); have a2 := neg_le_abs (L 0 - L 2)
    have a3 := le_abs_self (L 1 - L 2); have a4 := neg_le_abs (L 1 - L 2)
    have a5 := le_abs_self (L 0 - L 1); have a6 := neg_le_abs (L 0 - L 1)
    have a7 := abs_nonneg (L 0 - L 1)
    fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma isHilbert (x y : X) (hxy : x ≠ y) :
    ∃ a ∈ frontier K, ∃ b ∈ frontier K,
      x.pt ∈ openSegment ℝ a y.pt ∧ y.pt ∈ openSegment ℝ x.pt b ∧
      dist x y = 1 / 2 * Real.log (‖x.pt - b‖ / ‖y.pt - b‖ * (‖y.pt - a‖ / ‖x.pt - a‖)) := by
  set ρ : Fin 3 → ℝ := fun k => bary y.pt k / bary x.pt k with hρ
  have ρpos : ∀ k, 0 < ρ k := fun k => div_pos (pos y k) (pos x k)
  have hyρ : ∀ k, bary y.pt k = ρ k * bary x.pt k := fun k => by
    simp only [hρ]; field_simp [(pos x k).ne']
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ ρ Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  have hi' : ∀ k, ρ k ≤ ρ i := fun k => hi k (Finset.mem_univ _)
  have hj' : ∀ k, ρ j ≤ ρ k := fun k => hj k (Finset.mem_univ _)
  have sx := bary_sum x.pt; have sy := bary_sum y.pt
  have x0 := pos x 0; have x1 := pos x 1; have x2 := pos x 2
  have ρi1 : 1 < ρ i := by
    by_contra h; rw [not_lt] at h
    have le : ∀ k, bary y.pt k ≤ bary x.pt k := fun k => by
      rw [hyρ k]; have := pos x k; nlinarith [hi' k]
    have e0 : bary y.pt 0 = bary x.pt 0 := by linarith [le 0, le 1, le 2]
    have e1 : bary y.pt 1 = bary x.pt 1 := by linarith [le 0, le 1, le 2]
    exact hxy (bary_ext e0.symm e1.symm)
  have ρj1 : ρ j < 1 := by
    by_contra h; rw [not_lt] at h
    have le : ∀ k, bary x.pt k ≤ bary y.pt k := fun k => by
      rw [hyρ k]; have := pos x k; nlinarith [hj' k]
    have e0 : bary y.pt 0 = bary x.pt 0 := by linarith [le 0, le 1, le 2]
    have e1 : bary y.pt 1 = bary x.pt 1 := by linarith [le 0, le 1, le 2]
    exact hxy (bary_ext e0.symm e1.symm)
  have ρj0 := ρpos j
  set ta : ℝ := -1 / (ρ i - 1) with hta
  set tb : ℝ := 1 / (1 - ρ j) with htb
  have ta_neg : ta < 0 := by rw [hta]; apply div_neg_of_neg_of_pos (by norm_num); linarith
  have tb_gt : 1 < tb := by rw [htb, lt_div_iff₀ (by linarith)]; linarith
  set d : Point 2 := y.pt - x.pt with hd
  have dne : d ≠ 0 := by
    intro h; apply hxy; apply hp_ext; rw [hd, sub_eq_zero] at h; exact h.symm
  have dpos : 0 < ‖d‖ := norm_pos_iff.2 dne
  set a : Point 2 := x.pt + ta • d with ha
  set b : Point 2 := x.pt + tb • d with hb
  have ρi1' : ρ i - 1 ≠ 0 := by linarith
  have ρj1' : 1 - ρ j ≠ 0 := by linarith
  have ρj0' : ρ j ≠ 0 := ρj0.ne'
  have bary_a : ∀ k, bary a k = bary x.pt k * (ρ i - ρ k) / (ρ i - 1) := fun k => by
    rw [ha, hd, bary_line, hyρ k, hta]; field_simp; ring
  have bary_b : ∀ k, bary b k = bary x.pt k * (ρ k - ρ j) / (1 - ρ j) := fun k => by
    rw [hb, hd, bary_line, hyρ k, htb]; field_simp; ring
  have aK : a ∈ K := fun k => by
    rw [bary_a]; have h1 := pos x k; have h2 := hi' k
    apply div_nonneg (mul_nonneg h1.le (by linarith)) (by linarith)
  have bK : b ∈ K := fun k => by
    rw [bary_b]; have h1 := pos x k; have h2 := hj' k
    apply div_nonneg (mul_nonneg h1.le (by linarith)) (by linarith)
  refine ⟨a, mem_frontier_K aK i (by rw [bary_a]; simp), b, mem_frontier_K bK j (by rw [bary_b]; simp),
    ?_, ?_, ?_⟩
  · refine ⟨1 - 1 / ρ i, 1 / ρ i, ?_, by positivity, by ring, ?_⟩
    · rw [sub_pos, div_lt_one (by linarith)]; exact ρi1
    · rw [ha, hd, hta]
      have : ρ i - 1 ≠ 0 := by linarith
      have : ρ i ≠ 0 := by linarith
      apply pt_ext <;> simp <;> field_simp <;> ring
  · refine ⟨ρ j, 1 - ρ j, ρj0, by linarith, by ring, ?_⟩
    · rw [hb, hd, htb]
      have : 1 - ρ j ≠ 0 := by linarith
      apply pt_ext <;> simp <;> field_simp <;> ring
  · have n1 : ‖x.pt - b‖ = tb * ‖d‖ := by
      rw [hb, show x.pt - (x.pt + tb • d) = -(tb • d) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have n2 : ‖y.pt - b‖ = (tb - 1) * ‖d‖ := by
      rw [hb, show y.pt - (x.pt + tb • d) = (1 - tb) • d by rw [hd]; module, norm_smul,
        Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
    have n3 : ‖y.pt - a‖ = (1 - ta) * ‖d‖ := by
      rw [ha, show y.pt - (x.pt + ta • d) = (1 - ta) • d by rw [hd]; module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have n4 : ‖x.pt - a‖ = (-ta) * ‖d‖ := by
      rw [ha, show x.pt - (x.pt + ta • d) = -(ta • d) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_neg ta_neg]
    have hratio : ‖x.pt - b‖ / ‖y.pt - b‖ * (‖y.pt - a‖ / ‖x.pt - a‖) = ρ i / ρ j := by
      rw [n1, n2, n3, n4, hta, htb]
      have : ρ i - 1 ≠ 0 := by linarith
      have : 1 - ρ j ≠ 0 := by linarith
      have h1 := sub_pos.2 tb_gt; have h2 := neg_pos.2 ta_neg
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) ρj0']
      have : 0 < 1 - ρ j := by linarith
      have : 0 < ρ i - 1 := by linarith
      field_simp
      ring
    rw [hratio, dist_eq, ← N_neg, neg_sub]
    set L : Fin 3 → ℝ := fun k => Real.log (ρ k) with hL
    have hLk : ∀ k, L k = ℓ y k - ℓ x k := fun k => by
      simp only [hL, hρ, ℓ]; rw [Real.log_div (pos y k).ne' (pos x k).ne']
    have hN : N (u y - u x) = max (max |L 0 - L 2| |L 1 - L 2|) |L 0 - L 1| := by
      simp only [N, u, hLk]; simp; ring_nf
    rw [hN, maxdiff L i j (fun k => Real.log_le_log (ρpos k) (hi' k))
      (fun k => Real.log_le_log (ρpos j) (hj' k)), Real.log_div (by linarith) (by linarith)]
    ring


/-! ### Translations in the coordinates `u` -/

/-- the point whose coordinates are `u p + v` -/
noncomputable def tr (v : Fin 2 → ℝ) (p : X) : X := G (u p + v)

lemma u_tr (v : Fin 2 → ℝ) (p : X) : u (tr v p) = u p + v := u_G _

lemma dist_tr (v : Fin 2 → ℝ) (p q : X) : dist (tr v p) (tr v q) = dist p q := by
  rw [dist_eq, dist_eq, u_tr, u_tr, add_sub_add_right_eq_sub]

lemma isometry_tr (v : Fin 2 → ℝ) : Isometry (tr v) := Isometry.of_dist_eq (dist_tr v)

lemma dist_tr_tr (a b : Fin 2 → ℝ) (p : X) : dist (tr a p) (tr b p) = N (a - b) / 2 := by
  rw [dist_eq, u_tr, u_tr, add_sub_add_left_eq_sub]

lemma dist_self_tr (b : Fin 2 → ℝ) (p : X) : dist p (tr b p) = N b / 2 := by
  rw [dist_eq, u_tr, sub_add_cancel_left, N_neg]

lemma tr_tr (a b : Fin 2 → ℝ) (p : X) : tr a (tr b p) = tr (b + a) p := by
  apply u_injective; rw [u_tr, u_tr, u_tr, add_assoc]

lemma tr_neg (a : Fin 2 → ℝ) (p : X) : tr a (tr (-a) p) = p := by
  apply u_injective; rw [u_tr, u_tr]; abel

/-- the weight of `tr v p` -/
noncomputable def W (v : Fin 2 → ℝ) (p : X) : ℝ :=
  bary p.pt 0 * Real.exp (v 0) + bary p.pt 1 * Real.exp (v 1) + bary p.pt 2

lemma W_pos (v : Fin 2 → ℝ) (p : X) : 0 < W v p := by
  have := pos p 0; have := pos p 1; have := pos p 2; unfold W; positivity

lemma tr_pt (v : Fin 2 → ℝ) (p : X) :
    (tr v p).pt = mkPt (bary p.pt 0 * Real.exp (v 0) / W v p)
      (bary p.pt 1 * Real.exp (v 1) / W v p) := by
  have h0 := pos p 0; have h1 := pos p 1; have h2 := pos p 2
  have e0 := exp_u p 0; have e1 := exp_u p 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at e0 e1
  have hW := W_pos v p
  have hZ : Z (u p + v) = W v p / bary p.pt 2 := by
    unfold Z W; simp only [Pi.add_apply, Real.exp_add, e0, e1]; field_simp
  change mkPt _ _ = _
  simp only [Pi.add_apply, Real.exp_add, e0, e1, hZ]
  congr 1 <;> field_simp

lemma seg (p : X) (v w : Fin 2 → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hw : ∀ k, Real.exp (w k) = (1 + γ * Real.exp (v k)) / (1 + γ)) :
    (tr w p).pt ∈ segment ℝ p.pt (tr v p).pt := by
  have hW := W_pos v p
  have hWw := W_pos w p
  have hWw' : W w p = (1 + γ * W v p) / (1 + γ) := by
    unfold W; rw [hw 0, hw 1]; simp only [bary]; simp; field_simp; ring
  refine ⟨1 / (1 + γ * W v p), γ * W v p / (1 + γ * W v p), by positivity, by positivity,
    by field_simp, ?_⟩
  rw [tr_pt, tr_pt, hw 0, hw 1, hWw']
  apply pt_ext <;> simp [bary] <;> field_simp

lemma N_ordered (w : Fin 2 → ℝ) (h1 : 0 ≤ w 1) (h2 : w 1 ≤ w 0) : N w = w 0 := by
  unfold N
  rw [abs_of_nonneg h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  apply le_antisymm
  · exact max_le (max_le le_rfl h2) (by linarith)
  · exact le_max_of_le_left (le_max_left _ _)

lemma isMid (p : X) (v w : Fin 2 → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hw : ∀ k, Real.exp (w k) = (1 + γ * Real.exp (v k)) / (1 + γ))
    (h1 : N w = N v / 2) (h2 : N (w - v) = N v / 2) :
    (tr w p).pt ∈ segment ℝ p.pt (tr v p).pt ∧
      dist p (tr w p) = dist p (tr v p) / 2 ∧ dist (tr w p) (tr v p) = dist p (tr v p) / 2 := by
  refine ⟨seg p v w γ hγ hw, ?_, ?_⟩
  · rw [dist_self_tr, dist_self_tr, h1]
  · rw [dist_tr_tr, dist_self_tr, h2]


/-! ### The configuration -/

/-- ball centres and translation vectors (`A = 16`) -/
noncomputable def v1 : Fin 2 → ℝ := ![Real.log 256, Real.log 16]
noncomputable def w1 : Fin 2 → ℝ := ![Real.log 16, Real.log (32 / 17)]
noncomputable def v2 : Fin 2 → ℝ := ![Real.log 64, Real.log 16]
noncomputable def w2 : Fin 2 → ℝ := ![Real.log 8, Real.log (8 / 3)]

lemma log256 : Real.log 256 = 2 * Real.log 16 := by
  rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.log_pow]; norm_num
lemma log64 : Real.log 64 = 2 * Real.log 8 := by
  rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.log_pow]; norm_num
lemma log4 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
lemma log256' : Real.log 256 = Real.log 64 + Real.log 4 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

lemma lt_log {a b : ℝ} (ha : 0 < a) (h : a < b) : Real.log a < Real.log b := Real.log_lt_log ha h
lemma le_log {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : Real.log a ≤ Real.log b := Real.log_le_log ha h

lemma fam1_mid (p : X) :
    (tr w1 p).pt ∈ segment ℝ p.pt (tr v1 p).pt ∧
      dist p (tr w1 p) = dist p (tr v1 p) / 2 ∧ dist (tr w1 p) (tr v1 p) = dist p (tr v1 p) / 2 := by
  have l0 : 0 ≤ Real.log (32 / 17) := Real.log_nonneg (by norm_num)
  have l1 : Real.log (32 / 17) ≤ Real.log 16 := le_log (by norm_num) (by norm_num)
  have l2 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hv : N v1 = Real.log 256 := N_ordered v1 (by simp [v1]; linarith) (by simp [v1]; linarith [log256])
  refine isMid p v1 w1 (1 / 16) (by norm_num) ?_ ?_ ?_
  · intro k; fin_cases k <;> simp [v1, w1] <;> (repeat rw [Real.exp_log (by norm_num)]) <;> norm_num
  · rw [hv, N_ordered w1 (by simp [w1]; linarith) (by simp [w1]; linarith), log256]; simp [w1]
  · rw [hv, ← N_neg, neg_sub, N_ordered (v1 - w1) (by simp [v1, w1]; linarith)
      (by simp [v1, w1]; linarith [log256])]
    simp [v1, w1]; rw [log256]; ring

lemma fam2_mid (p : X) :
    (tr w2 p).pt ∈ segment ℝ p.pt (tr v2 p).pt ∧
      dist p (tr w2 p) = dist p (tr v2 p) / 2 ∧ dist (tr w2 p) (tr v2 p) = dist p (tr v2 p) / 2 := by
  have l0 : 0 ≤ Real.log (8 / 3) := Real.log_nonneg (by norm_num)
  have l1 : Real.log (8 / 3) ≤ Real.log 8 := le_log (by norm_num) (by norm_num)
  have l2 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have l3 : Real.log 16 - Real.log (8 / 3) ≤ Real.log 8 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; exact le_log (by norm_num) (by norm_num)
  have l4 : Real.log (8 / 3) ≤ Real.log 16 := le_log (by norm_num) (by norm_num)
  have l5 : Real.log 16 ≤ Real.log 64 := le_log (by norm_num) (by norm_num)
  have l6 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hv : N v2 = Real.log 64 := N_ordered v2 (by simp [v2]; linarith) (by simp [v2]; linarith)
  refine isMid p v2 w2 (1 / 8) (by norm_num) ?_ ?_ ?_
  · intro k; fin_cases k <;> simp [v2, w2] <;> (repeat rw [Real.exp_log (by norm_num)]) <;> norm_num
  · rw [hv, N_ordered w2 (by simp [w2]; linarith) (by simp [w2]; linarith), log64]; simp [w2]
  · rw [hv, ← N_neg, neg_sub, N_ordered (v2 - w2) (by simp [v2, w2]; linarith)
      (by simp [v2, w2]; linarith [log64])]
    simp [v2, w2]; rw [log64]; ring

noncomputable def c1 : X := G 0
noncomputable def c2 : X := tr v1 c1

lemma u_c1 : u c1 = 0 := u_G 0
lemma u_c2 : u c2 = v1 := by rw [c2, u_tr, u_c1, zero_add]

lemma dist_c1 (p : X) : dist p c1 = N (u p) / 2 := by rw [dist_eq, u_c1, sub_zero]
lemma dist_c2 (p : X) : dist p c2 = N (u p - v1) / 2 := by rw [dist_eq, u_c2]

noncomputable def B1 : Set X := Metric.ball c1 (Real.log 2)
noncomputable def B2 : Set X := Metric.ball c2 (Real.log 2)

lemma tr_mem_B2 {p : X} (hp : p ∈ B1) : tr v1 p ∈ B2 := by
  simp only [B1, B2, Metric.mem_ball] at hp ⊢
  rw [c2, dist_tr]; exact hp

lemma B2_eq : B2 = tr v1 '' B1 := by
  ext q; constructor
  · intro hq
    refine ⟨tr (-v1) q, ?_, tr_neg v1 q⟩
    simp only [B1, B2, Metric.mem_ball] at hq ⊢
    rw [← dist_tr v1, tr_neg, ← c2]; exact hq
  · rintro ⟨p, hp, rfl⟩; exact tr_mem_B2 hp

/-- the open box of extra midpoints, in the coordinates `u` -/
def O : Set (Fin 2 → ℝ) :=
  {x | Real.log (18 / 5) < x 0 - w2 0 ∧ x 0 - w2 0 < Real.log (19 / 5) ∧
    Real.log (16 / 5) < x 1 - w2 1 ∧ x 1 - w2 1 < Real.log (17 / 5)}

lemma isOpen_O : IsOpen O := by
  simp only [O, Set.ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
  · first
    | exact isOpen_lt continuous_const (by fun_prop)
    | exact isOpen_lt (by fun_prop) continuous_const

lemma O_nonempty : O.Nonempty := by
  refine ⟨w2 + ![Real.log (37 / 10), Real.log (33 / 10)], ?_⟩
  simp only [O, Set.mem_ofPred_eq, Pi.add_apply, add_sub_cancel_left]
  simp
  refine ⟨lt_log (by norm_num) (by norm_num), lt_log (by norm_num) (by norm_num),
    lt_log (by norm_num) (by norm_num), lt_log (by norm_num) (by norm_num)⟩

noncomputable def Wset : Set X := u ⁻¹' O

lemma N_lt {w : Fin 2 → ℝ} {L : ℝ} (h0 : |w 0| < L) (h1 : |w 1| < L) (h01 : |w 0 - w 1| < L) :
    N w < L := max_lt (max_lt h0 h1) h01

lemma fam2 : Wset ⊆ midpointSet B1 B2 := by
  intro z hz
  simp only [Wset, O, Set.mem_preimage, Set.mem_ofPred_eq] at hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  set p := tr (-w2) z with hp
  have hz' : tr w2 p = z := tr_neg w2 z
  have hu : u p = u z - w2 := by rw [hp, u_tr, sub_eq_add_neg]
  have F1 : 0 < Real.log (16 / 5) := Real.log_pos (by norm_num)
  have F2 : Real.log (17 / 5) < Real.log (18 / 5) := lt_log (by norm_num) (by norm_num)
  have F3 : Real.log (19 / 5) < Real.log 4 := lt_log (by norm_num) (by norm_num)
  have F3' : Real.log (19 / 5) - Real.log (16 / 5) < Real.log 4 := by linarith
  have L4 := log4
  have L256 := log256'
  have pB1 : p ∈ B1 := by
    simp only [B1, Metric.mem_ball, dist_c1, hu]
    have : N (u z - w2) < Real.log 4 := by
      apply N_lt <;> simp only [Pi.sub_apply]
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
    linarith
  have qB2 : tr v2 p ∈ B2 := by
    simp only [B2, Metric.mem_ball, dist_c2, u_tr, hu]
    have : N (u z - w2 + v2 - v1) < Real.log 4 := by
      apply N_lt <;> simp only [Pi.sub_apply, Pi.add_apply, v1, v2] <;> simp
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
    linarith
  refine ⟨p, pB1, tr v2 p, qB2, ?_⟩
  rw [← hz']; exact fam2_mid p

lemma disj : Disjoint (tr w1 '' Metric.closedBall c1 (Real.log 2)) Wset := by
  rw [Set.disjoint_left]
  rintro z ⟨q, hq, rfl⟩ hz
  simp only [Wset, O, Set.mem_preimage, Set.mem_ofPred_eq, u_tr] at hz
  obtain ⟨-, -, h3, -⟩ := hz
  simp only [Metric.mem_closedBall, dist_c1] at hq
  have F6 : Real.log 4 < Real.log (16 / 5) + Real.log (8 / 3) - Real.log (32 / 17) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    exact lt_log (by norm_num) (by norm_num)
  have hN : |u q 1| ≤ N (u q) := le_max_of_le_left (le_max_right _ _)
  have : u q 1 ≤ Real.log 4 := by
    have := le_abs_self (u q 1); rw [log4]; linarith
  simp only [Pi.add_apply, w1, w2] at h3
  simp at h3
  linarith


/-! ### Measures -/

noncomputable instance instMeas : MeasurableSpace X := borel X
instance instBorel : BorelSpace X := ⟨rfl⟩

lemma hausdorff_eq (d : ℝ) (S : Set X) : hausdorff d S = μH[d] S := rfl

lemma u_lip : LipschitzWith 2 u := LipschitzWith.of_dist_le_mul fun p q => by
  rw [dist_eq_norm, dist_eq]; have := norm_le_N (u p - u q); push_cast; linarith

lemma G_lip : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun a b => by
  rw [dist_eq, u_G, u_G, dist_eq_norm]; have := N_le (a - b); push_cast; linarith

lemma hμ : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
  have := hausdorffMeasure_pi_real (ι := Fin 2); simpa using this

lemma le_vol (S : Set X) : μH[2] S ≤ volume (u '' S) := by
  have hS : G '' (u '' S) = S := by rw [Set.image_image]; simp [G_u]
  calc μH[2] S = μH[2] (G '' (u '' S)) := by rw [hS]
    _ ≤ ((1 : NNReal) : ENNReal) ^ (2 : ℝ) * μH[2] (u '' S) :=
        G_lip.hausdorffMeasure_image_le (by norm_num) _
    _ = volume (u '' S) := by simp [hμ]

lemma vol_le (S : Set X) : volume (u '' S) ≤ 4 * μH[2] S := by
  calc volume (u '' S) = μH[2] (u '' S) := by rw [hμ]
    _ ≤ ((2 : NNReal) : ENNReal) ^ (2 : ℝ) * μH[2] S :=
        u_lip.hausdorffMeasure_image_le (by norm_num) _
    _ = 4 * μH[2] S := by
        congr 1; rw [ENNReal.rpow_two]; norm_num

lemma image_u_closedBall_sub :
    u '' Metric.closedBall c1 (Real.log 2) ⊆ Metric.closedBall 0 (2 * Real.log 2) := by
  rintro _ ⟨p, hp, rfl⟩
  simp only [Metric.mem_closedBall, dist_c1] at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have := norm_le_N (u p); linarith

lemma ball_sub_image_u_B1 : Metric.ball 0 (Real.log 2) ⊆ u '' B1 := by
  intro w hw
  refine ⟨G w, ?_, u_G w⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  simp only [B1, Metric.mem_ball, dist_c1, u_G]
  have := N_le w; linarith

lemma B1_pos : 0 < μH[2] B1 := by
  have h1 : 0 < volume (Metric.ball (0 : Fin 2 → ℝ) (Real.log 2)) :=
    Metric.measure_ball_pos _ _ (Real.log_pos (by norm_num))
  have h2 := (measure_mono ball_sub_image_u_B1).trans (vol_le B1)
  rcases eq_or_ne (μH[2] B1) 0 with h | h
  · rw [h, mul_zero] at h2; exact absurd h2 (not_le.2 h1)
  · exact pos_iff_ne_zero.2 h

lemma closedBall_eq :
    Metric.closedBall c2 (Real.log 2) = tr v1 '' Metric.closedBall c1 (Real.log 2) := by
  ext q; constructor
  · intro hq
    refine ⟨tr (-v1) q, ?_, tr_neg v1 q⟩
    simp only [Metric.mem_closedBall] at hq ⊢
    rw [← dist_tr v1, tr_neg, ← c2]; exact hq
  · rintro ⟨p, hp, rfl⟩
    simp only [Metric.mem_closedBall] at hp ⊢
    rw [c2, dist_tr]; exact hp

lemma Wset_open : IsOpen Wset := isOpen_O.preimage u_lip.continuous

lemma Wset_pos : 0 < μH[2] Wset := by
  have himg : u '' Wset = O := Set.image_preimage_eq O (fun w => ⟨G w, u_G w⟩)
  have h1 : 0 < volume O := isOpen_O.measure_pos volume O_nonempty
  have h2 := vol_le Wset; rw [himg] at h2
  rcases eq_or_ne (μH[2] Wset) 0 with h | h
  · rw [h, mul_zero] at h2; exact absurd h2 (not_le.2 h1)
  · exact pos_iff_ne_zero.2 h

lemma midpointSet_mono {B₁ B₂ B₁' B₂' : Set X} (h1 : B₁ ⊆ B₁') (h2 : B₂ ⊆ B₂') :
    midpointSet B₁ B₂ ⊆ midpointSet B₁' B₂' := by
  rintro z ⟨x, hx, y, hy, h⟩; exact ⟨x, h1 hx, y, h2 hy, h⟩

/-- The counterexample, for any `B₁` between the open and the closed ball of radius `log 2`
about `c1`, and `B₂` its translate (the corresponding ball about `c2`). -/
lemma core (B₁ B₂ : Set X) (h1 : B1 ⊆ B₁) (h2 : B₁ ⊆ Metric.closedBall c1 (Real.log 2))
    (h3 : B₂ = tr v1 '' B₁) :
    0 < μH[2] B₁ ∧ μH[2] B₁ < ⊤ ∧ μH[2] B₂ = μH[2] B₁ ∧
      μH[2] B₁ < μH[2] (midpointSet B₁ B₂) := by
  have hB2 : B2 ⊆ B₂ := by rw [B2_eq, h3]; exact Set.image_mono h1
  have htop : μH[2] B₁ < ⊤ :=
    (le_vol B₁).trans_lt ((measure_mono ((Set.image_mono h2).trans image_u_closedBall_sub)).trans_lt
      measure_closedBall_lt_top)
  refine ⟨B1_pos.trans_le (measure_mono h1), htop, ?_, ?_⟩
  · rw [h3]; exact (isometry_tr v1).hausdorffMeasure_image (Or.inl (by norm_num)) B₁
  · have f1 : tr w1 '' B₁ ⊆ midpointSet B₁ B₂ := by
      rintro z ⟨p, hp, rfl⟩
      exact ⟨p, hp, tr v1 p, by rw [h3]; exact ⟨p, hp, rfl⟩, fam1_mid p⟩
    have hsub : tr w1 '' B₁ ∪ Wset ⊆ midpointSet B₁ B₂ :=
      Set.union_subset f1 (fam2.trans (midpointSet_mono h1 hB2))
    have hdisj : Disjoint (tr w1 '' B₁) Wset := disj.mono_left (Set.image_mono h2)
    have hunion : μH[2] (tr w1 '' B₁ ∪ Wset) = μH[2] (tr w1 '' B₁) + μH[2] Wset :=
      measure_union hdisj Wset_open.measurableSet
    have hiso : μH[2] (tr w1 '' B₁) = μH[2] B₁ :=
      (isometry_tr w1).hausdorffMeasure_image (Or.inl (by norm_num)) B₁
    calc μH[2] B₁ < μH[2] B₁ + μH[2] Wset := ENNReal.lt_add_right htop.ne Wset_pos.ne'
      _ = μH[2] (tr w1 '' B₁ ∪ Wset) := by rw [hunion, hiso]
      _ ≤ μH[2] (midpointSet B₁ B₂) := measure_mono hsub

/-- The same counterexample with closed balls: the closed balls of radius `log 2` about `c1`
and `c2` have equal finite positive `2`-dimensional Hausdorff measure, and their midpoint set
has strictly larger measure. So the answer is "no" for closed metric balls as well. -/
theorem closed_balls_fail_too :
    0 < hausdorff 2 (Metric.closedBall c1 (Real.log 2)) ∧
      hausdorff 2 (Metric.closedBall c1 (Real.log 2)) < ⊤ ∧
      hausdorff 2 (Metric.closedBall c2 (Real.log 2)) =
        hausdorff 2 (Metric.closedBall c1 (Real.log 2)) ∧
      hausdorff 2 (Metric.closedBall c1 (Real.log 2)) <
        hausdorff 2 (midpointSet (Metric.closedBall c1 (Real.log 2))
          (Metric.closedBall c2 (Real.log 2))) :=
  core _ _ Metric.ball_subset_closedBall le_rfl closedBall_eq

end OMA_mo_164812_c2_aux

open OMA_mo_164812_c2_aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164812_c2.main) := by
  intro h
  obtain ⟨hpos, htop, hB2, hgt⟩ := core B1 B2 le_rfl Metric.ball_subset_closedBall B2_eq
  have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have key := h 2 K isCompact_K convex_K ⟨c1.pt, c1.mem⟩ instMetric isHilbert B1 B2 (μH[2] B1)
    ⟨c1, _, Or.inl rfl⟩ ⟨c2, _, Or.inl rfl⟩ hpos htop (by rw [e]; rfl) (by rw [e, hausdorff_eq, hB2])
  rw [e, hausdorff_eq] at key
  exact absurd key (not_le.2 hgt)
