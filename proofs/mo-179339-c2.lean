import OMAStatements.S_mo_179339_c2
import Mathlib

open Filter Topology Asymptotics Set Metric

namespace HZInv

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Local top order condition at `p`: Hoelder (`some α`) or Zygmund (`none`). -/
def Top (τ : Option ℝ) (p : E) (f : E → F) : Prop :=
  match τ with
  | some α => (fun z : E × E => f (z.1 + z.2) - f z.1) =O[𝓝 (p, 0)] fun z => ‖z.2‖ ^ α
  | none => (fun z : E × E => f (z.1 + z.2) - (2 : ℝ) • f z.1 + f (z.1 - z.2))
      =O[𝓝 (p, 0)] fun z => ‖z.2‖

/-- Admissible exponents. -/
def Adm (τ : Option ℝ) : Prop := ∀ α ∈ τ, 0 < α ∧ α < 1

lemma tendsto_fst0 (p : E) : Tendsto (fun z : E × E => z.1) (𝓝 (p, 0)) (𝓝 p) :=
  continuous_fst.tendsto' _ _ rfl

lemma tendsto_add0 (p : E) : Tendsto (fun z : E × E => z.1 + z.2) (𝓝 (p, 0)) (𝓝 p) :=
  (continuous_fst.add continuous_snd).tendsto' _ _ (by simp)

lemma tendsto_sub0 (p : E) : Tendsto (fun z : E × E => z.1 - z.2) (𝓝 (p, 0)) (𝓝 p) :=
  (continuous_fst.sub continuous_snd).tendsto' _ _ (by simp)

lemma tendsto_neg0 (p : E) :
    Tendsto (fun z : E × E => (z.1, -z.2)) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
  (continuous_fst.prodMk continuous_snd.neg).tendsto' _ _ (by simp)

lemma tendsto_snd0 (p : E) : Tendsto (fun z : E × E => ‖z.2‖) (𝓝 (p, 0)) (𝓝 0) :=
  (continuous_snd.norm).tendsto' _ _ (by simp)

/-- A `C¹` map has first differences `O(h)`. -/
lemma diff_of_C1 {f : E → F} {p : E} (hf : ContDiffAt ℝ 1 f p) :
    (fun z : E × E => f (z.1 + z.2) - f z.1) =O[𝓝 (p, 0)] fun z => ‖z.2‖ := by
  obtain ⟨K, t, ht, hK⟩ := hf.exists_lipschitzOnWith
  refine IsBigO.of_bound K ?_
  filter_upwards [tendsto_fst0 p ht, tendsto_add0 p ht] with z h1 h2
  simpa using hK.norm_sub_le h2 h1

lemma sq_le {t α : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : α < 1) (ha0 : 0 < α) : t ≤ t ^ α := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow ha0.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge h h1 ha.le

lemma norm_isBigO_rpow (p : E) {α : ℝ} (ha0 : 0 < α) (ha : α < 1) :
    (fun z : E × E => ‖z.2‖) =O[𝓝 (p, 0)] fun z => ‖z.2‖ ^ α := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [(tendsto_snd0 p).eventually (ge_mem_nhds one_pos)] with z hz
  have := sq_le (norm_nonneg z.2) hz ha ha0
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith

lemma second_eq (a b c : F) : a - (2 : ℝ) • b + c = (a - b) + (c - b) := by
  rw [two_smul]; abel

lemma diff_neg {f : E → F} {p : E} {φ : ℝ → ℝ}
    (h : (fun z : E × E => f (z.1 + z.2) - f z.1) =O[𝓝 (p, 0)] fun z => φ ‖z.2‖) :
    (fun z : E × E => f (z.1 - z.2) - f z.1) =O[𝓝 (p, 0)] fun z => φ ‖z.2‖ := by
  simpa [Function.comp_def, ← sub_eq_add_neg] using h.comp_tendsto (tendsto_neg0 p)

/-- `C¹` implies every top order condition. -/
lemma top_of_C1 {τ : Option ℝ} (hτ : Adm τ) {f : E → F} {p : E} (hf : ContDiffAt ℝ 1 f p) :
    Top τ p f := by
  have h := diff_of_C1 hf
  cases τ with
  | some α => exact h.trans (norm_isBigO_rpow p (hτ α rfl).1 (hτ α rfl).2)
  | none =>
    simp only [Top, second_eq]
    exact h.add (diff_neg (φ := fun t => t) h)

lemma top_clm {τ : Option ℝ} {f : E → F} {p : E} (L : F →L[ℝ] G) (h : Top τ p f) :
    Top τ p (fun x => L (f x)) := by
  cases τ with
  | some α =>
    simp only [Top, ← map_sub] at h ⊢
    exact (L.isBigO_comp _ _).trans h
  | none =>
    simp only [Top, ← map_sub, ← map_add, ← map_smul] at h ⊢
    exact (L.isBigO_comp _ _).trans h

lemma top_add {τ : Option ℝ} {f g : E → F} {p : E} (hf : Top τ p f) (hg : Top τ p g) :
    Top τ p (fun x => f x + g x) := by
  cases τ with
  | some α =>
    refine (IsBigO.add hf hg).congr_left fun z => ?_
    exact (add_sub_add_comm _ _ _ _).symm
  | none =>
    refine (IsBigO.add hf hg).congr_left fun z => ?_
    simp only [smul_add]; abel

lemma top_congr {τ : Option ℝ} {f g : E → F} {p : E} (hf : Top τ p f) (h : f =ᶠ[𝓝 p] g) :
    Top τ p g := by
  have h1 := (tendsto_fst0 p).eventually h
  have h2 := (tendsto_add0 p).eventually h
  have h3 := (tendsto_sub0 p).eventually h
  cases τ with
  | some α =>
    refine IsBigO.congr' hf ?_ EventuallyEq.rfl
    filter_upwards [h1, h2] with z a b
    rw [a, b]
  | none =>
    refine IsBigO.congr' hf ?_ EventuallyEq.rfl
    filter_upwards [h1, h2, h3] with z a b c
    rw [a, b, c]

/-- Doubling argument: a bounded function with the Zygmund condition is locally
Hoelder of exponent one half. -/
lemma half_of_zyg {f : E → F} {p : E} (hc : ContinuousAt f p) (h : Top none p f) :
    (fun z : E × E => f (z.1 + z.2) - f z.1) =O[𝓝 (p, 0)] fun z => √‖z.2‖ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  have hC := hC.bound
  have hM : ∀ᶠ x in 𝓝 p, ‖f x‖ ≤ ‖f p‖ + 1 :=
    (hc.norm.eventually (ge_mem_nhds (lt_add_one _)))
  obtain ⟨ρ, hρ, hρC⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨σ, hσ, hσM⟩ := Metric.eventually_nhds_iff.1 hM
  set M := ‖f p‖ + 1 with hMdef
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨r, hr, h1, h2⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r ≤ ρ ∧ 3 * r ≤ σ :=
    ⟨min ρ σ / 3, by positivity, by linarith [min_le_left ρ σ], by linarith [min_le_right ρ σ]⟩
  have hbd : ∀ x, ‖x - p‖ < 3 * r → ‖f x‖ ≤ M := fun x hx =>
    hσM (by rw [dist_eq_norm]; linarith)
  have hsd : ∀ x k, ‖x - p‖ < 3 * r → ‖k‖ < 3 * r →
      ‖f (x + k) - (2 : ℝ) • f x + f (x - k)‖ ≤ C * ‖k‖ := by
    intro x k hx hk
    have := @hρC (x, k) (by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      constructor <;> simp <;> linarith)
    simpa using this
  set K := 2 * M / √(r / 2) + 2 * C * √r with hK
  have hr2 : 0 < √(r / 2) := Real.sqrt_pos.2 (by linarith)
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ n : ℕ, ∀ x k, ‖x - p‖ < r → ‖k‖ < r → r ≤ 2 ^ n * ‖k‖ →
      ‖f (x + k) - f x‖ ≤ K * √‖k‖ := by
    intro n
    induction n with
    | zero => intro x k _ hk h; simp at h; linarith
    | succ n ih =>
      intro x k hx hk hn
      have hxk : ‖x + k - p‖ < 3 * r := by
        calc ‖x + k - p‖ = ‖(x - p) + k‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ < _ := by linarith
      by_cases hk2 : r / 2 ≤ ‖k‖
      · have a1 := hbd _ hxk
        have a2 := hbd x (by linarith)
        calc ‖f (x + k) - f x‖ ≤ ‖f (x + k)‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ 2 * M := by linarith
          _ = 2 * M / √(r / 2) * √(r / 2) := by field_simp
          _ ≤ K * √‖k‖ := by
            gcongr
            rw [hK]; have : 0 ≤ 2 * C * √r := by positivity
            linarith
      · have hk2 : ‖k‖ < r / 2 := not_le.1 hk2
        have e2 : ‖(2 : ℝ) • k‖ = 2 * ‖k‖ := by rw [norm_smul]; norm_num
        have i1 := ih x ((2 : ℝ) • k) hx (by rw [e2]; linarith) (by
          rw [e2]; rw [pow_succ] at hn; linarith)
        have i2 := hsd (x + k) k hxk (by linarith)
        have e : f (x + k) - f x = (1 / 2 : ℝ) • (f (x + (2 : ℝ) • k) - f x)
            - (1 / 2 : ℝ) • (f (x + k + k) - (2 : ℝ) • f (x + k) + f (x + k - k)) := by
          rw [show x + k + k = x + (2 : ℝ) • k by rw [two_smul]; abel, add_sub_cancel_right]
          module
        have hs : √‖(2 : ℝ) • k‖ ≤ 3 / 2 * √‖k‖ := by
          rw [e2, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _)]
          nlinarith [norm_nonneg k]
        have hkk : ‖k‖ ≤ √r * √‖k‖ := by
          nth_rewrite 1 [← Real.mul_self_sqrt (norm_nonneg k)]
          gcongr
        have hKC : 2 * C * √r ≤ K := by
          rw [hK]; have : 0 ≤ 2 * M / √(r / 2) := by positivity
          linarith
        have hsn := Real.sqrt_nonneg ‖k‖
        calc ‖f (x + k) - f x‖ ≤ 1 / 2 * (K * √‖(2 : ℝ) • k‖) + 1 / 2 * (C * ‖k‖) := by
              rw [e]
              refine (norm_sub_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              gcongr
          _ ≤ 1 / 2 * (K * (3 / 2 * √‖k‖)) + 1 / 2 * (C * (√r * √‖k‖)) := by gcongr
          _ ≤ K * √‖k‖ := by nlinarith [mul_le_mul_of_nonneg_right hKC hsn]
  refine IsBigO.of_bound K ?_
  have ev : ∀ᶠ z : E × E in 𝓝 (p, 0), z.1 ∈ ball p r ∧ z.2 ∈ ball (0 : E) r :=
    prod_mem_nhds (ball_mem_nhds p hr) (ball_mem_nhds 0 hr)
  filter_upwards [ev] with z hz
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hz1 : ‖z.1 - p‖ < r := by simpa [dist_eq_norm] using hz.1
  have hz2 : ‖z.2‖ < r := by simpa using hz.2
  by_cases h0 : z.2 = 0
  · simp [h0]
  · have hpos : 0 < ‖z.2‖ := norm_pos_iff.2 h0
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ‖z.2‖) (one_lt_two)
    exact key n _ _ hz1 hz2 (by rw [div_lt_iff₀ hpos] at hn; exact hn.le)

/-- Uniform second order Taylor bound of a `C²` map. -/
lemma taylor2 {φ : F → G} {q : F} (hφ : ContDiffAt ℝ 2 φ q) :
    (fun z : F × F => φ z.2 - φ z.1 - fderiv ℝ φ z.1 (z.2 - z.1))
      =O[𝓝 (q, q)] fun z => ‖z.2 - z.1‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) q := hφ.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have hd : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ φ x :=
    (hφ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and ht)
  refine IsBigO.of_bound K ?_
  filter_upwards [prod_mem_nhds (ball_mem_nhds q hr) (ball_mem_nhds q hr)] with z hz
  have hseg : segment ℝ z.1 z.2 ⊆ ball q r := (convex_ball q r).segment_subset hz.1 hz.2
  have := (convex_segment z.1 z.2).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := φ) (f' := fderiv ℝ φ) (φ := fderiv ℝ φ z.1) (C := K * ‖z.2 - z.1‖)
    (fun x hx => (hb x (hseg hx)).1.hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => by
      refine (hK.norm_sub_le (hb x (hseg hx)).2 (hb _ hz.1).2).trans ?_
      gcongr
      exact norm_sub_le_of_mem_segment hx)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [this, pow_two ‖z.2 - z.1‖, mul_assoc (K : ℝ) ‖z.2 - z.1‖ ‖z.2 - z.1‖]

lemma second_of_C2 {g : E → F} {q : E} (hg : ContDiffAt ℝ 2 g q) :
    (fun z : E × E => g (z.1 + z.2) - (2 : ℝ) • g z.1 + g (z.1 - z.2))
      =O[𝓝 (q, 0)] fun z => ‖z.2‖ ^ 2 := by
  have h := taylor2 hg
  have a := h.comp_tendsto ((tendsto_fst0 q).prodMk_nhds (tendsto_add0 q))
  have b := h.comp_tendsto ((tendsto_fst0 q).prodMk_nhds (tendsto_sub0 q))
  simp only [Function.comp_def, add_sub_cancel_left, sub_sub_cancel_left, norm_neg, map_neg]
    at a b
  refine (a.add b).congr_left fun z => ?_
  rw [second_eq]; abel

/-- Outer composition with a `C²` map. -/
lemma top_postcomp {τ : Option ℝ} {φ : F → G} {f : E → F} {p : E}
    (hφ : ContDiffAt ℝ 2 φ (f p)) (hc : ContinuousAt f p) (hf : Top τ p f) :
    Top τ p (fun x => φ (f x)) := by
  have t0 : Tendsto (fun z : E × E => f z.1) (𝓝 (p, 0)) (𝓝 (f p)) :=
    Tendsto.comp hc (tendsto_fst0 p)
  have t1 : Tendsto (fun z : E × E => f (z.1 + z.2)) (𝓝 (p, 0)) (𝓝 (f p)) :=
    Tendsto.comp hc (tendsto_add0 p)
  have t2 : Tendsto (fun z : E × E => f (z.1 - z.2)) (𝓝 (p, 0)) (𝓝 (f p)) :=
    Tendsto.comp hc (tendsto_sub0 p)
  cases τ with
  | some α =>
    obtain ⟨K, t, ht, hK⟩ := (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
    refine IsBigO.trans (IsBigO.of_bound K ?_) hf
    filter_upwards [t0 ht, t1 ht] with z h0 h1
    exact hK.norm_sub_le h1 h0
  | none =>
    have hh := half_of_zyg hc hf
    have hh' := diff_neg (φ := fun t => √t) hh
    have sq : ∀ u : E × E → F, u =O[𝓝 (p, 0)] (fun z => √‖z.2‖) →
        (fun z => ‖u z‖ ^ 2) =O[𝓝 (p, 0)] fun z => ‖z.2‖ := by
      intro u hu
      refine (hu.norm_left.pow 2).congr_right fun z => ?_
      exact Real.sq_sqrt (norm_nonneg _)
    have T := taylor2 hφ
    have a := (T.comp_tendsto (t0.prodMk_nhds t1)).trans (sq _ hh)
    have b := (T.comp_tendsto (t0.prodMk_nhds t2)).trans (sq _ hh')
    have hD : (fun z : E × E => fderiv ℝ φ (f z.1)) =O[𝓝 (p, 0)] fun _ => (1 : ℝ) :=
      (((hφ.fderiv_right (m := 1) (by norm_num)).continuousAt.tendsto).comp t0).isBigO_one ℝ
    have c : (fun z : E × E => fderiv ℝ φ (f z.1)
        (f (z.1 + z.2) - (2 : ℝ) • f z.1 + f (z.1 - z.2))) =O[𝓝 (p, 0)] fun z => ‖z.2‖ := by
      have c1 := hD.norm_left.mul (IsBigO.norm_left hf)
      simp only [one_mul] at c1
      refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)) c1
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact ContinuousLinearMap.le_opNorm _ _
    refine ((a.add b).add c).congr_left fun z => ?_
    simp only [Function.comp_def, second_eq, map_add]
    abel

/-- Inner composition with a `C²` map. -/
lemma top_precomp {τ : Option ℝ} (hτ : Adm τ) {f : F → G} {g : E → F} {q : E}
    (hg : ContDiffAt ℝ 2 g q) (hc : ContinuousAt f (g q)) (hf : Top τ (g q) f) :
    Top τ q (fun x => f (g x)) := by
  have g1 := diff_of_C1 (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have gc := hg.continuousAt
  have t0 : Tendsto (fun z : E × E => g z.1) (𝓝 (q, 0)) (𝓝 (g q)) :=
    Tendsto.comp gc (tendsto_fst0 q)
  have t1 : Tendsto (fun z : E × E => g (z.1 + z.2)) (𝓝 (q, 0)) (𝓝 (g q)) :=
    Tendsto.comp gc (tendsto_add0 q)
  have t2 : Tendsto (fun z : E × E => g (z.1 - z.2)) (𝓝 (q, 0)) (𝓝 (g q)) :=
    Tendsto.comp gc (tendsto_sub0 q)
  cases τ with
  | some α =>
    have T : Tendsto (fun z : E × E => (g z.1, g (z.1 + z.2) - g z.1)) (𝓝 (q, 0))
        (𝓝 (g q, 0)) := t0.prodMk_nhds (by simpa using t1.sub t0)
    have a := IsBigO.comp_tendsto hf T
    simp only [Function.comp_def, add_sub_cancel] at a
    refine a.trans ?_
    exact g1.norm_left.rpow (hτ α rfl).1.le (Eventually.of_forall fun z => norm_nonneg _)
  | none =>
    have g1' := diff_neg (φ := fun t => t) g1
    have g2 := second_of_C2 hg
    set c : E × E → F := fun z => (1 / 2 : ℝ) • (g (z.1 + z.2) + g (z.1 - z.2)) with hcd
    set k : E × E → F := fun z => (1 / 2 : ℝ) • (g (z.1 + z.2) - g (z.1 - z.2)) with hkd
    have tc : Tendsto c (𝓝 (q, 0)) (𝓝 (g q)) := by
      have := (t1.add t2).const_smul (1 / 2 : ℝ)
      convert this using 2
      module
    have tk : Tendsto k (𝓝 (q, 0)) (𝓝 0) := by
      simpa [hkd] using (t1.sub t2).const_smul (1 / 2 : ℝ)
    have kO : k =O[𝓝 (q, 0)] fun z => ‖z.2‖ := by
      refine ((g1.sub g1').const_smul_left (1 / 2 : ℝ)).congr_left fun z => ?_
      simp [hkd]
    have a := (IsBigO.comp_tendsto hf (tc.prodMk_nhds tk)).trans kO.norm_left
    have dO : (fun z => c z - g z.1) =O[𝓝 (q, 0)] fun z => ‖z.2‖ ^ 2 := by
      refine (g2.const_smul_left (1 / 2 : ℝ)).congr_left fun z => ?_
      simp only [hcd, Pi.smul_apply]; module
    have T : Tendsto (fun z : E × E => (g z.1, c z - g z.1)) (𝓝 (q, 0)) (𝓝 (g q, 0)) :=
      t0.prodMk_nhds (by simpa using tc.sub t0)
    have b := (half_of_zyg hc hf).comp_tendsto T
    simp only [Function.comp_def, add_sub_cancel] at b
    have sO : (fun z : E × E => √‖c z - g z.1‖) =O[𝓝 (q, 0)] fun z => ‖z.2‖ := by
      obtain ⟨C, hC0, hC⟩ := dO.exists_nonneg
      refine IsBigO.of_bound (√C) ?_
      filter_upwards [hC.bound] with z hz
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_norm]
      rw [Real.norm_of_nonneg (by positivity)] at hz
      calc √‖c z - g z.1‖ ≤ √(C * ‖z.2‖ ^ 2) := Real.sqrt_le_sqrt hz
        _ = _ := by rw [Real.sqrt_mul hC0, Real.sqrt_sq (norm_nonneg _)]
    refine (a.add ((b.trans sO).const_smul_left (2 : ℝ))).congr_left fun z => ?_
    have e1 : c z + k z = g (z.1 + z.2) := by simp only [hcd, hkd]; module
    have e2 : c z - k z = g (z.1 - z.2) := by simp only [hcd, hkd]; module
    simp only [Function.comp_def, e1, e2, Pi.smul_apply]
    module

/-- The local class of order `m` plus top condition. -/
def Cls (τ : Option ℝ) (m : ℕ) (p : E) (f : E → F) : Prop :=
  ContDiffAt ℝ m f p ∧ Top τ p (iteratedFDeriv ℝ m f)

lemma cls_of_smooth {τ : Option ℝ} (hτ : Adm τ) {m : ℕ} {p : E} {f : E → F}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f p) : Cls τ m p f := by
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ m), top_of_C1 hτ ?_⟩
  exact hf.iteratedFDeriv_right (by push_cast; rw [add_comm])

lemma top_isom {τ : Option ℝ} {f : E → F} {p : E} (L : F ≃ₗᵢ[ℝ] G) :
    Top τ p (fun x => L (f x)) ↔ Top τ p f := by
  refine ⟨fun h => ?_, fun h => top_clm (L.toContinuousLinearEquiv : F →L[ℝ] G) h⟩
  simpa using top_clm (L.symm.toContinuousLinearEquiv : G →L[ℝ] F) h

lemma cls_zero {τ : Option ℝ} {p : E} {f : E → F} :
    Cls τ 0 p f ↔ ContDiffAt ℝ 0 f p ∧ Top τ p f := by
  unfold Cls
  rw [iteratedFDeriv_zero_eq_comp]
  exact and_congr Iff.rfl (top_isom _)

lemma iter_succ (m : ℕ) (f : E → F) :
    ∃ L : (E [×m]→L[ℝ] (E →L[ℝ] F)) ≃ₗᵢ[ℝ] (E [×(m + 1)]→L[ℝ] F),
      iteratedFDeriv ℝ (m + 1) f = fun x => L (iteratedFDeriv ℝ m (fderiv ℝ f) x) :=
  ⟨(continuousMultilinearCurryRightEquiv' ℝ m E F).symm,
    funext fun _ => iteratedFDeriv_succ_eq_comp_right⟩

lemma top_iter_succ {τ : Option ℝ} (m : ℕ) (p : E) (f : E → F) :
    Top τ p (iteratedFDeriv ℝ (m + 1) f) ↔ Top τ p (iteratedFDeriv ℝ m (fderiv ℝ f)) := by
  obtain ⟨L, hL⟩ := iter_succ m f
  rw [hL]
  exact top_isom (E := E) (F := E [×m]→L[ℝ] (E →L[ℝ] F)) (G := E [×(m + 1)]→L[ℝ] F) L

lemma cls_succ {τ : Option ℝ} {m : ℕ} {p : E} {f : E → F}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f p) : Cls τ (m + 1) p f ↔ Cls τ m p (fderiv ℝ f) := by
  have h1 : ContDiffAt ℝ m (fderiv ℝ f) p := hf.fderiv_right (by push_cast; rfl)
  exact ⟨fun h => ⟨h1, (top_iter_succ m p f).1 h.2⟩, fun h => ⟨hf, (top_iter_succ m p f).2 h.2⟩⟩

lemma cls_congr {τ : Option ℝ} {m : ℕ} {p : E} {f g : E → F} (hf : Cls τ m p f)
    (h : f =ᶠ[𝓝 p] g) : Cls τ m p g :=
  ⟨hf.1.congr_of_eventuallyEq h.symm, top_congr hf.2 (h.iteratedFDeriv ℝ m)⟩

lemma cls_clm {τ : Option ℝ} {m : ℕ} {p : E} {f : E → F} (L : F →L[ℝ] G) (hf : Cls τ m p f) :
    Cls τ m p (fun x => L (f x)) := by
  refine ⟨L.contDiff.contDiffAt.comp p hf.1, ?_⟩
  have h := top_clm (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => E) F G L)
    hf.2
  refine top_congr h ?_
  filter_upwards [hf.1.eventually (by simp)] with x hx
  exact (L.iteratedFDeriv_comp_left hx le_rfl).symm

lemma cls_add {τ : Option ℝ} {m : ℕ} {p : E} {f g : E → F} (hf : Cls τ m p f)
    (hg : Cls τ m p g) : Cls τ m p (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, top_congr (top_add hf.2 hg.2) ?_⟩
  filter_upwards [hf.1.eventually (by simp), hg.1.eventually (by simp)] with x h1 h2
  exact (iteratedFDeriv_add_apply h1 h2).symm

lemma cls_prod {τ : Option ℝ} {m : ℕ} {p : E} {f : E → F} {g : E → G} (hf : Cls τ m p f)
    (hg : Cls τ m p g) : Cls τ m p (fun x => (f x, g x)) := by
  simpa using cls_add (cls_clm (ContinuousLinearMap.inl ℝ F G) hf)
    (cls_clm (ContinuousLinearMap.inr ℝ F G) hg)

lemma cls_pred {τ : Option ℝ} (hτ : Adm τ) {m : ℕ} {p : E} {f : E → F}
    (hf : Cls τ (m + 1) p f) : Cls τ m p f := cls_of_smooth hτ hf.1

/-- Outer composition with a smooth map preserves the class. -/
lemma cls_postcomp {τ : Option ℝ} (hτ : Adm τ) {p : E} (m : ℕ) :
    ∀ (F G : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] (φ : F → G) (f : E → F), ContDiffAt ℝ (⊤ : ℕ∞) φ (f p) →
      Cls τ m p f → Cls τ m p (fun x => φ (f x)) := by
  induction m with
  | zero =>
    intro F G _ _ _ _ φ f hφ hf
    rw [cls_zero] at hf ⊢
    exact ⟨(hφ.of_le (by simp)).comp p hf.1,
      top_postcomp (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hf.1.continuousAt hf.2⟩
  | succ m ih =>
    intro F G _ _ _ _ φ f hφ hf
    have hφ' : ContDiffAt ℝ (m + 1 : ℕ) φ (f p) := hφ.of_le (by exact_mod_cast le_top)
    rw [cls_succ (f := fun x => φ (f x)) (hφ'.comp p hf.1)]
    have hD : Cls τ m p (fderiv ℝ f) := (cls_succ hf.1).1 hf
    have h := ih (F × (E →L[ℝ] F)) (E →L[ℝ] G) (fun u => (fderiv ℝ φ u.1).comp u.2)
      (fun x => (f x, fderiv ℝ f x))
      (by
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ φ) (f p) := hφ.fderiv_right (by simp)
        exact ContDiffAt.clm_comp
          (ContDiffAt.comp (f p, fderiv ℝ f p) h1 contDiffAt_fst) contDiffAt_snd)
      (cls_prod (cls_pred hτ hf) hD)
    refine cls_congr h ?_
    filter_upwards [hf.1.eventually (by simp),
      hf.1.continuousAt.eventually (hφ'.eventually (by simp))] with x h1 h2
    exact (fderiv_comp x (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp))).symm

/-- Inner composition with a `C^(m+1)` and `C²` map preserves the class. -/
lemma cls_precomp {τ : Option ℝ} (hτ : Adm τ) {g : E → F} {q : E} (hg2 : ContDiffAt ℝ 2 g q)
    (m : ℕ) : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → G),
      ContDiffAt ℝ (m + 1 : ℕ) g q →
      Cls τ m (g q) f → Cls τ m q (fun x => f (g x)) := by
  induction m with
  | zero =>
    intro G _ _ f _ hf
    rw [cls_zero] at hf ⊢
    exact ⟨hf.1.comp q (hg2.of_le (by simp)), top_precomp hτ hg2 hf.1.continuousAt hf.2⟩
  | succ m ih =>
    intro G _ _ f hg hf
    have hg1 : ContDiffAt ℝ (m + 1 : ℕ) g q := hg.of_le (by exact_mod_cast Nat.le_succ _)
    rw [cls_succ (f := fun x => f (g x)) (hf.1.comp q hg1)]
    have a := ih (F →L[ℝ] G) (fderiv ℝ f) hg1 ((cls_succ hf.1).1 hf)
    have b : Cls τ m q (fderiv ℝ g) :=
      cls_of_smooth hτ (hg.fderiv_right (by push_cast; rfl))
    have h := cls_postcomp hτ m _ (E →L[ℝ] G)
      (fun u : (F →L[ℝ] G) × (E →L[ℝ] F) => u.1.comp u.2) _
      (contDiffAt_fst.clm_comp contDiffAt_snd) (cls_prod a b)
    refine cls_congr h ?_
    filter_upwards [hg1.eventually (by simp),
      hg1.continuousAt.eventually (hf.1.eventually (by simp))] with x h1 h2
    exact (fderiv_comp x (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp))).symm

/-- The inverse function theorem in the local class. -/
lemma cls_inverse [CompleteSpace E] {τ : Option ℝ} (hτ : Adm τ) {m : ℕ} (hm : 1 ≤ m)
    {f g : E → E} {q : E} (hg : ContDiffAt ℝ (m + 1 : ℕ) g q)
    (hf : Cls τ (m + 1) (g q) f) (A : E ≃L[ℝ] E) (hA : (A : E →L[ℝ] E) = fderiv ℝ f (g q))
    (hfg : ∀ᶠ y in 𝓝 q, f (g y) = y) : Cls τ (m + 1) q g := by
  rw [cls_succ hg]
  have hg2 : ContDiffAt ℝ 2 g q := hg.of_le (by exact_mod_cast Nat.succ_le_succ hm)
  have a := cls_precomp hτ hg2 m _ (fderiv ℝ f) hg ((cls_succ hf.1).1 hf)
  have h := cls_postcomp hτ m _ _ ContinuousLinearMap.inverse _
    (by rw [← hA]; exact contDiffAt_map_inverse A) a
  refine cls_congr h ?_
  have hc : ContinuousAt (fun x => fderiv ℝ f (g x)) q := a.1.continuousAt
  have hev : ∀ᶠ x in 𝓝 q, ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = fderiv ℝ f (g x) := by
    have hn : Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) ∈ 𝓝 (fderiv ℝ f (g q)) := by
      rw [← hA]; exact A.nhds
    exact hc.eventually hn
  filter_upwards [hev, hfg.eventually_nhds, hg.eventually (by simp),
      hg.continuousAt.eventually (hf.1.eventually (by simp))] with x ⟨B, hB⟩ hx h1 h2
  have e1 : fderiv ℝ (fun y => f (g y)) x = ContinuousLinearMap.id ℝ E := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun y => y) hx]
    exact fderiv_fun_id
  have e2 := fderiv_comp x (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp))
  have e3 : (B : E →L[ℝ] E).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ E := by
    rw [hB, ← e1]; exact e2.symm
  rw [← hB, ContinuousLinearMap.inverse_equiv]
  ext v
  have := congrArg (fun L : E →L[ℝ] E => B.symm (L v)) e3
  simpa using this.symm

open OMA.S_mo_179339_c2 (IsHolderZygmund)

lemma hz_mono {r : ℝ} {Ω Ω' : Set E} {u : E → F} (h : IsHolderZygmund r Ω u) (hs : Ω' ⊆ Ω) :
    IsHolderZygmund r Ω' u := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l, h1.mono hs, fun k hk => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := h2 k hk
    exact ⟨M, fun x hx => hM x (hs hx)⟩
  · rcases h3 with ⟨α, a1, a2, a3, C, hC⟩ | ⟨a, C, hC⟩
    · exact Or.inl ⟨α, a1, a2, a3, C, fun x hx y hy => hC x (hs hx) y (hs hy)⟩
    · exact Or.inr ⟨a, C, fun x k hx h1 h2 => hC x k (hs hx) (hs h1) (hs h2)⟩

/-- Near the centre, the local class gives order, boundedness and the top condition for all
points and steps in a small ball. -/
lemma small_ball {τ : Option ℝ} {l : ℕ} {p : E} {f : E → F} (h : Cls τ l p f)
    {P : E × E → Prop} (hP : ∀ᶠ z in 𝓝 (p, (0 : E)), P z) :
    ∃ r > 0, ContDiffOn ℝ l f (ball p r) ∧
      (∀ k ≤ l, ∃ M : ℝ, ∀ x ∈ ball p r, ‖iteratedFDeriv ℝ k f x‖ ≤ M) ∧
      ∀ x k, x ∈ ball p r → x + k ∈ ball p r → P (x, k) := by
  have hb : ∀ᶠ x in 𝓝 p, ∀ k ∈ Set.Iic l,
      ‖iteratedFDeriv ℝ k f x‖ ≤ ‖iteratedFDeriv ℝ k f p‖ + 1 := by
    refine (Filter.eventually_all_finite (Set.finite_Iic l)).2 fun k hk => ?_
    have hc : ContinuousAt (iteratedFDeriv ℝ k f) p :=
      (h.1.iteratedFDeriv_right (m := 0) (by
        rw [zero_add]; exact_mod_cast hk)).continuousAt
    exact hc.norm.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hb.and (h.1.eventually (by simp)))
  obtain ⟨σ, hσ, h2⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨min ρ (σ / 2), by positivity, ?_, ?_, ?_⟩
  · intro x hx
    exact (h1 x (ball_subset_ball (min_le_left _ _) hx)).2.contDiffWithinAt
  · intro k hk
    exact ⟨_, fun x hx => (h1 x (ball_subset_ball (min_le_left _ _) hx)).1 k hk⟩
  · intro x k hx hk
    have a1 : dist x p < σ / 2 := (mem_ball.1 hx).trans_le (min_le_right _ _)
    have a2 : dist (x + k) p < σ / 2 := (mem_ball.1 hk).trans_le (min_le_right _ _)
    have a3 : ‖k‖ < σ := by
      have := dist_triangle_right (x + k) x p
      rw [dist_eq_norm, add_sub_cancel_left] at this
      linarith
    refine h2 ?_
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by linarith, by simpa using a3⟩

lemma hz_of_holder {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {l : ℕ} {p : E} {f : E → F}
    (h : Cls (some α) l p f) : ∃ r > 0, IsHolderZygmund (l + α) (ball p r) f := by
  obtain ⟨C, hC⟩ := IsBigO.bound h.2
  obtain ⟨r, hr, a, b, c⟩ := small_ball h hC
  refine ⟨r, hr, l, a, b, Or.inl ⟨α, h0, h1, rfl, C, fun x hx y hy => ?_⟩⟩
  have := c y (x - y) hy (by simpa using hx)
  simp only [add_sub_cancel] at this
  rwa [Real.norm_of_nonneg (by positivity)] at this

lemma hz_of_zygmund {l : ℕ} {p : E} {f : E → F}
    (h : Cls none l p f) : ∃ r > 0, IsHolderZygmund (l + 1) (ball p r) f := by
  obtain ⟨C, hC⟩ := IsBigO.bound h.2
  obtain ⟨r, hr, a, b, c⟩ := small_ball h hC
  refine ⟨r, hr, l, a, b, Or.inr ⟨rfl, C, fun x k hx hk _ => ?_⟩⟩
  simpa using c x k hx hk

/-- From the space on an open set to the local class at a point, uniformly in the type of the
top condition. -/
lemma exists_cls {s : ℝ} (hs : 2 < s) {Ω : Set E} {f : E → F} {p : E} (hΩ : IsOpen Ω)
    (hp : p ∈ Ω) (h : IsHolderZygmund s Ω f) :
    ∃ (τ : Option ℝ) (m : ℕ), Adm τ ∧ 1 ≤ m ∧ Cls τ (m + 1) p f ∧
      ∀ (q : F) (g : F → E), Cls τ (m + 1) q g → ∃ r > 0, IsHolderZygmund s (ball q r) g := by
  obtain ⟨l, h1, -, h3⟩ := h
  have hN := hΩ.mem_nhds hp
  have hd : ContDiffAt ℝ l f p := h1.contDiffAt hN
  have hl : 1 < l := by
    have : (1 : ℝ) < l := by
      rcases h3 with ⟨α, _, _, _, _⟩ | ⟨_, _⟩ <;> linarith
    exact_mod_cast this
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have e0 := (tendsto_fst0 p).eventually hN
  have e1 := (tendsto_add0 p).eventually hN
  have e2 := (tendsto_sub0 p).eventually hN
  rcases h3 with ⟨α, a1, a2, a3, C, hC⟩ | ⟨a, C, hC⟩
  · refine ⟨some α, m, ?_, by omega, ⟨hd, ?_⟩, ?_⟩
    · intro β hβ
      cases hβ
      exact ⟨a1, a2⟩
    · refine IsBigO.of_bound C ?_
      filter_upwards [e0, e1] with z h0 h1
      rw [Real.norm_of_nonneg (by positivity)]
      simpa using hC _ h1 _ h0
    · intro q g hg
      rw [a3]
      exact hz_of_holder a1 a2 hg
  · refine ⟨none, m, ?_, by omega, ⟨hd, ?_⟩, ?_⟩
    · intro β hβ
      cases hβ
    · refine IsBigO.of_bound C ?_
      filter_upwards [e0, e1, e2] with z h0 h1 h2
      rw [norm_norm]
      exact hC _ _ h0 h1 h2
    · intro q g hg
      rw [a]
      exact hz_of_zygmund hg

/-- The theorem in a complete normed space. -/
theorem core [CompleteSpace E] (s : ℝ) (hs : 2 < s) (Ω : Set E) (Φ : E → E) (hΩ : IsOpen Ω)
    (h0 : (0 : E) ∈ Ω) (hΦ : IsHolderZygmund s Ω Φ) (hA : (fderiv ℝ Φ 0).IsInvertible) :
    (∃ (U V : Set E) (g : E → E),
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ U ⊆ Ω ∧ Φ 0 ∈ V ∧
      Set.MapsTo Φ U V ∧ Set.MapsTo g V U ∧
      (∀ x ∈ U, g (Φ x) = x) ∧ (∀ y ∈ V, Φ (g y) = y) ∧
      IsHolderZygmund s V g) ∧
    (∀ g : E → E, ContinuousAt g (Φ 0) → g (Φ 0) = 0 → (∀ᶠ y in 𝓝 (Φ 0), Φ (g y) = y) →
      ∃ V : Set E, IsOpen V ∧ Φ 0 ∈ V ∧ IsHolderZygmund s V g) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨τ, m, hτ, hm, hcls, hback⟩ := exists_cls hs hΩ h0 hΦ
  have hn : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hder : HasFDerivAt Φ (A : E →L[ℝ] E) 0 := by
    rw [hA]
    exact (hcls.1.differentiableAt hn).hasFDerivAt
  let e := (hcls.1.toOpenPartialHomeomorph Φ hder hn).restrOpen Ω hΩ
  have hcoe : ∀ x, e x = Φ x := fun _ => rfl
  have hsrc : (0 : E) ∈ e.source :=
    ⟨hcls.1.mem_toOpenPartialHomeomorph_source hder hn, h0⟩
  have hsub : e.source ⊆ Ω := fun x hx => hx.2
  have htgt : Φ 0 ∈ e.target := e.map_source hsrc
  have hsymm0 : e.symm (Φ 0) = 0 := e.left_inv hsrc
  have hright : ∀ y ∈ e.target, Φ (e.symm y) = y := fun y hy => e.right_inv hy
  have hg : ContDiffAt ℝ (m + 1 : ℕ) e.symm (Φ 0) := by
    refine e.contDiffAt_symm (f₀' := A) htgt ?_ ?_
    · rw [hsymm0]; exact hder
    · rw [hsymm0]; exact hcls.1
  have hinv : Cls τ (m + 1) (Φ 0) e.symm := by
    refine cls_inverse hτ hm hg (by rw [hsymm0]; exact hcls) A (by rw [hsymm0]; exact hA) ?_
    filter_upwards [e.open_target.mem_nhds htgt] with y hy
    exact hright y hy
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hz⟩ := hback _ _ hinv
    refine ⟨e.source ∩ e ⁻¹' ball (Φ 0) r, e.target ∩ ball (Φ 0) r, e.symm,
      e.isOpen_inter_preimage isOpen_ball, e.open_target.inter isOpen_ball,
      ⟨hsrc, mem_ball_self hr⟩, fun x hx => hsub hx.1, ⟨htgt, mem_ball_self hr⟩,
      fun x hx => ⟨e.map_source hx.1, hx.2⟩, fun y hy => ⟨e.map_target hy.1, ?_⟩,
      fun x hx => e.left_inv hx.1, fun y hy => hright y hy.1,
      hz_mono hz Set.inter_subset_right⟩
    rw [Set.mem_preimage, e.right_inv hy.1]
    exact hy.2
  · intro g hgc hg0 hgi
    have hev : (e.symm : E → E)
        =ᶠ[𝓝 (Φ 0)] g := by
      have hm1 : ∀ᶠ y in 𝓝 (Φ 0), g y ∈ e.source :=
        hgc.eventually (by rw [hg0]; exact e.open_source.mem_nhds hsrc)
      filter_upwards [hm1, hgi] with y h1 h2
      calc e.symm y = e.symm (Φ (g y)) := by rw [h2]
        _ = g y := e.left_inv h1
    obtain ⟨r, hr, hz⟩ := hback _ _ (cls_congr hinv hev)
    exact ⟨ball (Φ 0) r, isOpen_ball, mem_ball_self hr, hz⟩

end HZInv

theorem OMA.solution : type_of% @OMA.S_mo_179339_c2.main :=
  fun _ s hs Ω Φ hΩ h0 hΦ hA => HZInv.core s hs Ω Φ hΩ h0 hΦ hA
