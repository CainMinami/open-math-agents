import OMAStatements.S_arxiv_2208_12912_c2
import Mathlib

namespace P2208_12912
open OMA.S_arxiv_2208_12912_c2 Matrix Filter Topology

/-- First coordinate in the frame turned by the unit vector `(c, s)`. -/
def X (c s : ℝ) (p : Fin 2 → ℝ) : ℝ := c * p 0 + s * p 1
/-- Second coordinate in the turned frame. -/
def Y (c s : ℝ) (p : Fin 2 → ℝ) : ℝ := -s * p 0 + c * p 1

/-- A direction in which all points of `V` have different coordinates. -/
lemma direction (V : Finset (Fin 2 → ℝ)) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
    ∀ u ∈ V, ∀ v ∈ V, u ≠ v → X c s u ≠ X c s v ∧ Y c s u ≠ Y c s v := by
  let bad : Set ℝ := ⋃ u ∈ V, ⋃ v ∈ V,
    {-(u 0 - v 0) / (u 1 - v 1), (u 1 - v 1) / (u 0 - v 0)}
  have hbad : bad.Finite := by
    refine V.finite_toSet.biUnion fun u _ => V.finite_toSet.biUnion fun v _ => ?_
    exact Set.toFinite _
  obtain ⟨t, ht⟩ := hbad.infinite_compl.nonempty
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq := Real.sq_sqrt hpos.le
  have hr : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 hpos
  set r := √(1 + t ^ 2)
  refine ⟨1 / r, t / r, ?_, fun u hu v hv huv => ?_⟩
  · field_simp; linarith
  · have ht' : t ≠ -(u 0 - v 0) / (u 1 - v 1) ∧ t ≠ (u 1 - v 1) / (u 0 - v 0) := by
      constructor <;> rintro h <;> apply ht <;> simp only [bad, Set.mem_iUnion] <;>
        refine ⟨u, hu, v, hv, ?_⟩ <;> rw [← h] <;> simp
    have hd : u 0 - v 0 ≠ 0 ∨ u 1 - v 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply huv
      funext i
      fin_cases i
      · simpa using sub_eq_zero.1 hcon.1
      · simpa using sub_eq_zero.1 hcon.2
    constructor
    · intro h
      have h1 : (u 0 - v 0) + t * (u 1 - v 1) = 0 := by
        unfold X at h; field_simp at h; linarith
      have h2 : u 1 - v 1 ≠ 0 := by
        intro h0; rw [h0] at h1; rcases hd with hd | hd
        · exact hd (by linarith)
        · exact hd h0
      exact ht'.1 (by rw [eq_div_iff h2]; linarith)
    · intro h
      have h1 : -t * (u 0 - v 0) + (u 1 - v 1) = 0 := by
        unfold Y at h; field_simp at h; linarith
      have h2 : u 0 - v 0 ≠ 0 := by
        intro h0; rw [h0] at h1; rcases hd with hd | hd
        · exact hd h0
        · exact hd (by linarith)
      exact ht'.2 (by rw [eq_div_iff h2]; linarith)

section
variable {K : Set (Fin 2 → ℝ)} {c s : ℝ}

/-- Translate along the second axis of the turned frame. -/
def up (c s : ℝ) (p : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ := ![p 0 - s * t, p 1 + c * t]

lemma X_up (p : Fin 2 → ℝ) (t : ℝ) : X c s (up c s p t) = X c s p := by
  simp [X, up]; ring
lemma Y_up (hcs : c ^ 2 + s ^ 2 = 1) (p : Fin 2 → ℝ) (t : ℝ) : Y c s (up c s p t) = Y c s p + t := by
  simp [Y, up]; linear_combination t * hcs

lemma up_cont (p : Fin 2 → ℝ) : Continuous (up c s p) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [up] <;> fun_prop

lemma up_zero (p : Fin 2 → ℝ) : up c s p 0 = p := by
  funext i; fin_cases i <;> simp [up]

lemma up_mem {p : Fin 2 → ℝ} (hp : p ∈ interior K) : ∀ᶠ t in 𝓝 (0 : ℝ), up c s p t ∈ interior K := by
  have h := (up_cont (c := c) (s := s) p).tendsto 0
  rw [up_zero] at h
  exact h (isOpen_interior.mem_nhds hp)

lemma X_comb (p q : Fin 2 → ℝ) (t : ℝ) : X c s (p + t • (q - p)) = X c s p + t * (X c s q - X c s p) := by
  simp [X]; ring
lemma Y_comb (p q : Fin 2 → ℝ) (t : ℝ) : Y c s (p + t • (q - p)) = Y c s p + t * (Y c s q - Y c s p) := by
  simp [Y]; ring

/-- `y` is the height of an interior point whose abscissa is within `η` of that of `v`. -/
def Near (K : Set (Fin 2 → ℝ)) (c s η : ℝ) (v : Fin 2 → ℝ) (y : ℝ) : Prop :=
  ∃ p ∈ interior K, Y c s p = y ∧ |X c s p - X c s v| < η

/-- Some interior point has the height of `v`: then all heights near that of `v` are fine. -/
lemma near_mid (hK : Convex ℝ K) (hcs : c ^ 2 + s ^ 2 = 1) {v p : Fin 2 → ℝ} (hv : v ∈ K)
    (hp : p ∈ interior K) (hY : Y c s p = Y c s v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 (Y c s v), Near K c s η v y := by
  obtain ⟨t, ht0, ht1, htη⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * |X c s p - X c s v| < η := by
    have hd : 0 < |X c s p - X c s v| + 1 := by positivity
    refine ⟨min 1 (η / (|X c s p - X c s v| + 1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ η / (|X c s p - X c s v| + 1) * |X c s p - X c s v| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ < η / (|X c s p - X c s v| + 1) * (|X c s p - X c s v| + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = η := by field_simp
  have hw := hK.add_smul_sub_mem_interior hv hp ⟨ht0, ht1⟩
  have hc : Tendsto (fun y => y - Y c s v) (𝓝 (Y c s v)) (𝓝 0) := by
    have : Continuous fun y => y - Y c s v := by fun_prop
    simpa using this.tendsto (Y c s v)
  filter_upwards [hc.eventually (up_mem (c := c) (s := s) hw)] with y hy
  refine ⟨_, hy, ?_, ?_⟩
  · rw [Y_up hcs, Y_comb, hY]; ring
  · rw [X_up, X_comb, add_sub_cancel_left, abs_mul, abs_of_pos ht0]; exact htη

/-- Heights strictly between `v` and an interior point, close to `v`, are fine. -/
lemma near_ext (hK : Convex ℝ K) {v q : Fin 2 → ℝ} (hv : v ∈ K)
    (hq : q ∈ interior K) (hY : Y c s q ≠ Y c s v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 (Y c s v), 0 < (y - Y c s v) / (Y c s q - Y c s v) → Near K c s η v y := by
  have hd : Y c s q - Y c s v ≠ 0 := sub_ne_zero.2 hY
  have hc : Continuous fun y => (y - Y c s v) / (Y c s q - Y c s v) := by fun_prop
  have h1 : Tendsto (fun y => (y - Y c s v) / (Y c s q - Y c s v)) (𝓝 (Y c s v)) (𝓝 0) := by
    simpa using hc.tendsto (Y c s v)
  have h2 : Tendsto (fun y => |(y - Y c s v) / (Y c s q - Y c s v) * (X c s q - X c s v)|)
      (𝓝 (Y c s v)) (𝓝 0) := by
    simpa using (h1.mul_const (X c s q - X c s v)).abs
  filter_upwards [h1.eventually (gt_mem_nhds one_pos), h2.eventually (gt_mem_nhds hη)] with y hy1 hy2 hy0
  refine ⟨_, hK.add_smul_sub_mem_interior hv hq ⟨hy0, hy1.le⟩, ?_, ?_⟩
  · rw [Y_comb]; field_simp; ring
  · rw [X_comb, add_sub_cancel_left]; exact hy2

/-- An interior point at a height strictly between an interior point and a point of `K`. -/
lemma mid_height (hK : Convex ℝ K) {w q : Fin 2 → ℝ} (hw : w ∈ K)
    (hq : q ∈ interior K) {y : ℝ} (h : 0 < (y - Y c s w) / (Y c s q - Y c s w))
    (h1 : (y - Y c s w) / (Y c s q - Y c s w) ≤ 1) : ∃ p ∈ interior K, Y c s p = y := by
  have hd : Y c s q - Y c s w ≠ 0 := by
    intro h0; rw [h0, div_zero] at h; exact lt_irrefl _ h
  refine ⟨_, hK.add_smul_sub_mem_interior hw hq ⟨h, h1⟩, ?_⟩
  rw [Y_comb]; field_simp; ring

end

/-- The containment of shadows at the level of the vertices, in the turned frame. -/
lemma core (V : Finset (Fin 2 → ℝ)) (hint : (interior (convexHull ℝ (V : Set (Fin 2 → ℝ)))).Nonempty)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hdir : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → X c s u ≠ X c s v ∧ Y c s u ≠ Y c s v) (η : ℝ) (hη : 0 < η) :
    ∃ a b o₁ o₂ : ℝ, a ^ 2 + b ^ 2 = 1 ∧ ∀ v ∈ V,
      |a * (X c s v - o₁) - b * (Y c s v - o₂) + o₁ - X c s v| < η ∧
      Near (convexHull ℝ (V : Set (Fin 2 → ℝ))) c s η v (b * (X c s v - o₁) + a * (Y c s v - o₂) + o₂) := by
  set K := convexHull ℝ (V : Set (Fin 2 → ℝ)) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hVK : ∀ v ∈ V, v ∈ K := fun v hv => subset_convexHull ℝ _ hv
  obtain ⟨q, hq⟩ := hint
  have hne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [hKdef] at hq
  obtain ⟨vt, hvt, hmax⟩ := V.exists_max_image (Y c s) hne
  obtain ⟨vb, hvb, hmin⟩ := V.exists_min_image (Y c s) hne
  have hYlin : ∀ (a b : ℝ) (p r : Fin 2 → ℝ), Y c s (a • p + b • r) = a * Y c s p + b * Y c s r := by
    intro a b p r; simp [Y]; ring
  have hmaxK : ∀ p ∈ K, Y c s p ≤ Y c s vt := by
    have : K ⊆ {p | Y c s p ≤ Y c s vt} := by
      refine convexHull_min (fun v hv => hmax v hv) ?_
      intro p hp r hr a b ha hb hab
      simp only [Set.mem_ofPred_eq] at *
      rw [hYlin]
      calc _ ≤ a * Y c s vt + b * Y c s vt := by gcongr
        _ = Y c s vt := by rw [← add_mul, hab, one_mul]
    exact this
  have hminK : ∀ p ∈ K, Y c s vb ≤ Y c s p := by
    have : K ⊆ {p | Y c s vb ≤ Y c s p} := by
      refine convexHull_min (fun v hv => hmin v hv) ?_
      intro p hp r hr a b ha hb hab
      simp only [Set.mem_ofPred_eq] at *
      rw [hYlin]
      calc Y c s vb = a * Y c s vb + b * Y c s vb := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := by gcongr
    exact this
  have hev := up_mem (c := c) (s := s) hq
  have hqt : Y c s q < Y c s vt := by
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      self_mem_nhdsWithin).exists
    have := hmaxK _ (interior_subset ht)
    rw [Y_up hcs] at this
    have ht0 : 0 < t := ht0
    linarith
  have hqb : Y c s vb < Y c s q := by
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
      self_mem_nhdsWithin).exists
    have := hminK _ (interior_subset ht)
    rw [Y_up hcs] at this
    have ht0 : t < 0 := ht0
    linarith
  have htb : vt ≠ vb := by rintro h; rw [h] at hqt; linarith
  have hX := (hdir vt hvt vb hvb htb).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ * (X c s vt - X c s vb) < 0 := ⟨-(X c s vt - X c s vb), by
    have := mul_self_pos.2 (sub_ne_zero.2 hX); linarith⟩
  set o₁ := (X c s vt + X c s vb) / 2 with ho1
  set o₂ := (Y c s vt + Y c s vb) / 2 with ho2
  let y : (Fin 2 → ℝ) → ℝ → ℝ := fun v τ =>
    Real.sin (σ * τ) * (X c s v - o₁) + Real.cos (σ * τ) * (Y c s v - o₂) + o₂
  have hyc : ∀ v, Tendsto (y v) (𝓝[>] 0) (𝓝 (Y c s v)) := by
    intro v
    have h1 : Continuous (y v) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [y, mul_zero, Real.sin_zero, Real.cos_zero] at h2
    have h3 : 0 * (X c s v - o₁) + 1 * (Y c s v - o₂) + o₂ = Y c s v := by ring
    rw [h3] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hxc : ∀ v, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      |Real.cos (σ * τ) * (X c s v - o₁) - Real.sin (σ * τ) * (Y c s v - o₂) + o₁ - X c s v| < η := by
    intro v
    have h1 : Continuous fun τ : ℝ =>
      |Real.cos (σ * τ) * (X c s v - o₁) - Real.sin (σ * τ) * (Y c s v - o₂) + o₁ - X c s v| := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, Real.sin_zero, Real.cos_zero] at h2
    have h3 : |1 * (X c s v - o₁) - 0 * (Y c s v - o₂) + o₁ - X c s v| = 0 := by
      rw [abs_eq_zero]; ring
    rw [h3] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hη)
  -- sign of `sin (σ τ)` for small positive `τ`
  have hsin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Real.sin (σ * τ) * (X c s vt - X c s vb) < 0 := by
    have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), |σ * τ| < 1 := by
      have h1 : Continuous fun τ : ℝ => |σ * τ| := by fun_prop
      have h2 := h1.tendsto 0
      simp only [mul_zero, abs_zero] at h2
      exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with τ h1 h0
    have h0 : 0 < τ := h0
    have hpi := Real.pi_gt_three
    rw [abs_lt] at h1
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hX) with hn | hp
    · have hσ0 : 0 < σ := by by_contra h; nlinarith
      exact mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) hn
    · have hσ0 : σ < 0 := by by_contra h; nlinarith
      exact mul_neg_of_neg_of_pos (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_neg_of_pos hσ0 h0)
        (by linarith)) hp
  have hnear : ∀ v ∈ V, ∀ᶠ τ in 𝓝[>] (0 : ℝ), Near K c s η v (y v τ) := by
    intro v hv
    by_cases h1 : v = vt
    · subst h1
      filter_upwards [(hyc v).eventually (near_ext hK (hVK v hv) hq hqt.ne hη), hsin] with τ h2 h3
      apply h2
      refine div_pos_of_neg_of_neg ?_ (by linarith)
      have h4 := Real.cos_le_one (σ * τ)
      have h5 : y v τ - Y c s v = Real.sin (σ * τ) * (X c s v - X c s vb) / 2
          - (1 - Real.cos (σ * τ)) * ((Y c s v - Y c s vb) / 2) := by
        simp only [y, ho1, ho2]; ring
      have h6 : 0 ≤ (1 - Real.cos (σ * τ)) * ((Y c s v - Y c s vb) / 2) :=
        mul_nonneg (by linarith) (by linarith)
      rw [h5]; linarith
    by_cases h1' : v = vb
    · subst h1'
      filter_upwards [(hyc v).eventually (near_ext hK (hVK v hv) hq hqb.ne' hη), hsin] with τ h2 h3
      apply h2
      refine div_pos ?_ (by linarith)
      have h4 := Real.cos_le_one (σ * τ)
      have h5 : y v τ - Y c s v = -(Real.sin (σ * τ) * (X c s vt - X c s v)) / 2
          + (1 - Real.cos (σ * τ)) * ((Y c s vt - Y c s v) / 2) := by
        simp only [y, ho1, ho2]; ring
      have h6 : 0 ≤ (1 - Real.cos (σ * τ)) * ((Y c s vt - Y c s v) / 2) :=
        mul_nonneg (by linarith) (by linarith)
      rw [h5]; linarith
    · have h2 : Y c s v < Y c s vt := lt_of_le_of_ne (hmax v hv) (hdir v hv vt hvt h1).2
      have h3 : Y c s vb < Y c s v := lt_of_le_of_ne (hmin v hv) (hdir v hv vb hvb h1').2.symm
      obtain ⟨p, hp, hpY⟩ : ∃ p ∈ interior K, Y c s p = Y c s v := by
        rcases le_total (Y c s v) (Y c s q) with h4 | h4
        · refine mid_height hK (hVK vb hvb) hq (div_pos (by linarith) (by linarith)) ?_
          rw [div_le_one (by linarith)]; linarith
        · refine mid_height hK (hVK vt hvt) hq (div_pos_of_neg_of_neg (by linarith) (by linarith)) ?_
          rw [div_le_one_of_neg (by linarith)]; linarith
      exact (hyc v).eventually (near_mid hK hcs (hVK v hv) hp hpY hη)
  have hall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v ∈ V,
      |Real.cos (σ * τ) * (X c s v - o₁) - Real.sin (σ * τ) * (Y c s v - o₂) + o₁ - X c s v| < η ∧
      Near K c s η v (y v τ) :=
    (Filter.eventually_all_finset V).2 fun v hv => (hxc v).and (hnear v hv)
  obtain ⟨τ, hτ⟩ := hall.exists
  exact ⟨Real.cos (σ * τ), Real.sin (σ * τ), o₁, o₂, Real.cos_sq_add_sin_sq _, hτ⟩

lemma rupert (V : Finset (Fin 2 → ℝ)) (h : ℝ) (hh : 0 < h)
    (hint : (interior (convexHull ℝ (V : Set (Fin 2 → ℝ)))).Nonempty) : IsRupert (prism V h) := by
  obtain ⟨c, s, hcs, hdir⟩ := direction V
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ V, |X c s v| ≤ R := by
    refine ⟨∑ v ∈ V, |X c s v|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v hv => ?_⟩
    exact Finset.single_le_sum (f := fun v => |X c s v|) (fun _ _ => abs_nonneg _) hv
  -- the tilt
  obtain ⟨C, S, hCS, hS, hC⟩ : ∃ C S : ℝ, C ^ 2 + S ^ 2 = 1 ∧ 0 < S ∧ |1 - C| * (R + 1) < S * h / 4 := by
    have hRp : 0 < R + 1 := by linarith
    obtain ⟨S, hS0, hS1, hS2⟩ : ∃ S : ℝ, 0 < S ∧ S ≤ 1 / 2 ∧ S * (R + 1) ≤ h / 8 := by
      refine ⟨min (1 / 2) (h / (8 * (R + 1))), by positivity, min_le_left _ _, ?_⟩
      calc _ ≤ h / (8 * (R + 1)) * (R + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hRp.le
        _ = h / 8 := by field_simp
    have h1 : 0 ≤ 1 - S ^ 2 := by nlinarith
    have h2 := Real.sq_sqrt h1
    have h3 := Real.sqrt_nonneg (1 - S ^ 2)
    set C := √(1 - S ^ 2)
    have h4 : C ≤ 1 := by nlinarith
    have h5 : 1 - C ≤ S ^ 2 := by nlinarith
    refine ⟨C, S, by linarith, hS0, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    calc (1 - C) * (R + 1) ≤ S ^ 2 * (R + 1) := mul_le_mul_of_nonneg_right h5 hRp.le
      _ = S * (S * (R + 1)) := by ring
      _ ≤ S * (h / 8) := mul_le_mul_of_nonneg_left hS2 hS0.le
      _ < S * h / 4 := by nlinarith [mul_pos hS0 hh]
  obtain ⟨a, b, o₁, o₂, hab, hv⟩ := core V hint c s hcs hdir (min 1 (S * h / 4)) (by positivity)
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![a * c + b * s, a * s - b * c, 0; b * c - a * s, b * s + a * c, 0; 0, 0, 1]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![C * c, C * s, S; -s, c, 0; -(S * c), -(S * s), C]
  have hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
        first | ring1 | linear_combination (a ^ 2 + b ^ 2) * hcs + hab
    · simp [A, Matrix.det_fin_three]
      linear_combination (a ^ 2 + b ^ 2) * hcs + hab
  have hB : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
        first | ring1 | linear_combination hcs | linear_combination C ^ 2 * hcs + hCS |
          linear_combination S ^ 2 * hcs + hCS | linear_combination (-C * S) * hcs
    · simp [B, Matrix.det_fin_three]
      linear_combination (C ^ 2 + S ^ 2) * hcs + hCS
  have sA : ∀ x : Fin 3 → ℝ, shadow A x = ![a * X c s ![x 0, x 1] - b * Y c s ![x 0, x 1],
      b * X c s ![x 0, x 1] + a * Y c s ![x 0, x 1]] := by
    intro x
    funext i
    fin_cases i <;> simp [shadow, A, X, Y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have sB : ∀ x : Fin 3 → ℝ, shadow B x = ![C * X c s ![x 0, x 1] + S * x 2, Y c s ![x 0, x 1]] := by
    intro x
    funext i
    fin_cases i <;> simp [shadow, B, X, Y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  set K := convexHull ℝ (V : Set (Fin 2 → ℝ)) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hshconv : Convex ℝ (shadow B '' prism V h) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
    refine ⟨α • x + β • y, ⟨?_, ?_⟩, ?_⟩
    · have := hK hx.1 hy.1 hα hβ hαβ
      convert this using 1
      funext i; fin_cases i <;> simp
    · calc |(α • x + β • y) 2| ≤ |α * x 2| + |β * y 2| := abs_add_le _ _
        _ = α * |x 2| + β * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
        _ ≤ α * h + β * h := by gcongr <;> [exact hx.2; exact hy.2]
        _ = h := by rw [← add_mul, hαβ, one_mul]
    · rw [sB, sB, sB]
      funext i; fin_cases i <;> simp [X, Y] <;> ring
  -- points in the interior of the big shadow
  have hin : ∀ p ∈ interior K, ∀ x' : ℝ, |x' - C * X c s p| < S * h →
      ![x', Y c s p] ∈ interior (shadow B '' prism V h) := by
    intro p hp x' hx'
    rw [mem_interior]
    refine ⟨{u : Fin 2 → ℝ | up c s p (u 1 - Y c s p) ∈ interior K ∧ |u 0 - C * X c s p| < S * h}, ?_, ?_, ?_⟩
    · rintro u ⟨hu1, hu2⟩
      refine ⟨![up c s p (u 1 - Y c s p) 0, up c s p (u 1 - Y c s p) 1, (u 0 - C * X c s p) / S], ⟨?_, ?_⟩, ?_⟩
      · have h1 : ![up c s p (u 1 - Y c s p) 0, up c s p (u 1 - Y c s p) 1] = up c s p (u 1 - Y c s p) := by
          funext i; fin_cases i <;> rfl
        simpa [h1] using interior_subset hu1
      · have : |(u 0 - C * X c s p) / S| ≤ h := by
          rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]; linarith
        simpa using this
      · rw [sB]
        have h1 : ![up c s p (u 1 - Y c s p) 0, up c s p (u 1 - Y c s p) 1] = up c s p (u 1 - Y c s p) := by
          funext i; fin_cases i <;> rfl
        funext i
        fin_cases i
        · simp [h1, X_up]; field_simp; ring
        · simp [h1, Y_up hcs]
    · refine IsOpen.inter ?_ ?_
      · refine isOpen_interior.preimage ((up_cont p).comp ?_)
        fun_prop
      · have h1 : Continuous fun u : Fin 2 → ℝ => |u 0 - C * X c s p| := by fun_prop
        exact isOpen_lt h1 continuous_const
    · refine ⟨?_, by simpa using hx'⟩
      simpa [up_zero] using hp
  refine ⟨A, hA, B, hB, ![-(a * o₁ - b * o₂) + o₁, -(b * o₁ + a * o₂) + o₂], fun x hx => ?_⟩
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => ![a * X c s p - b * Y c s p + (-(a * o₁ - b * o₂) + o₁),
      b * X c s p + a * Y c s p + (-(b * o₁ + a * o₂) + o₂)]
  have hsub : K ⊆ {p | g p ∈ interior (shadow B '' prism V h)} := by
    refine convexHull_min (fun v hvV => ?_) ?_
    · obtain ⟨h1, p, hp, hpY, hpX⟩ := hv v hvV
      have h2 := hin p hp (a * (X c s v - o₁) - b * (Y c s v - o₂) + o₁) (by
        have e1 : min 1 (S * h / 4) ≤ 1 := min_le_left _ _
        have e2 : min 1 (S * h / 4) ≤ S * h / 4 := min_le_right _ _
        have e3 : |X c s p| ≤ R + 1 := by
          have := abs_add_le (X c s p - X c s v) (X c s v)
          rw [sub_add_cancel] at this
          linarith [hR v hvV]
        have e4 : a * (X c s v - o₁) - b * (Y c s v - o₂) + o₁ - C * X c s p
            = (a * (X c s v - o₁) - b * (Y c s v - o₂) + o₁ - X c s v) + (X c s v - X c s p)
              + (1 - C) * X c s p := by ring
        rw [e4]
        have e5 : |(1 - C) * X c s p| ≤ |1 - C| * (R + 1) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
        rw [abs_sub_comm] at hpX
        have := abs_add_three (a * (X c s v - o₁) - b * (Y c s v - o₂) + o₁ - X c s v) (X c s v - X c s p)
          ((1 - C) * X c s p)
        linarith [mul_pos hS hh])
      rw [hpY] at h2
      change g v ∈ interior (shadow B '' prism V h)
      have h3 : g v = ![a * (X c s v - o₁) - b * (Y c s v - o₂) + o₁,
          b * (X c s v - o₁) + a * (Y c s v - o₂) + o₂] := by
        funext i
        fin_cases i
        · simp [g]; ring
        · simp [g]; ring
      rw [h3]; exact h2
    · intro p hp r hr α β hα hβ hαβ
      have h1 := hshconv.interior hp hr hα hβ hαβ
      change g (α • p + β • r) ∈ interior (shadow B '' prism V h)
      obtain rfl : β = 1 - α := by linarith
      have h3 : g (α • p + (1 - α) • r) = α • g p + (1 - α) • g r := by
        funext i
        fin_cases i
        · simp [g, X, Y]; ring
        · simp [g, X, Y]; ring
      rw [h3]; exact h1
  have h1 : g ![x 0, x 1] ∈ interior (shadow B '' prism V h) := hsub hx.1
  have h3 : shadow A x + ![-(a * o₁ - b * o₂) + o₁, -(b * o₁ + a * o₂) + o₂] = g ![x 0, x 1] := by
    rw [sA]
    funext i
    fin_cases i
    · simp [g]
    · simp [g]
  rw [h3]; exact h1

end P2208_12912

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12912_c2.main :=
  fun V h hh hint => P2208_12912.rupert V h hh hint
