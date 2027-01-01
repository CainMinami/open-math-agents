import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R2

-- Step wp-erdos-oler-conjecture.R1.H3.R2.H1: hypothesis H1 of reduction wp-erdos-oler-conjecture.R1.H3.R2
-- Credit: @granaria

namespace OMA.P_wp_erdos_oler_conjecture_R1_H3_R2_H1

open OMA.S_wp_erdos_oler_conjecture OMA.R_wp_erdos_oler_conjecture_R1_H3_R2

/-- Law of cosines for complex numbers via polar representation `z = ‖z‖ (cos arg z + i sin arg z)`. -/
private lemma complex_norm_sub_sq (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) := by
  have hu := Complex.norm_mul_cos_add_sin_mul_I u
  have hv := Complex.norm_mul_cos_add_sin_mul_I v
  have hure : u.re = ‖u‖ * Real.cos u.arg := by
    conv_lhs => rw [← hu]
    simp
  have huim : u.im = ‖u‖ * Real.sin u.arg := by
    conv_lhs => rw [← hu]
    simp
  have hvre : v.re = ‖v‖ * Real.cos v.arg := by
    conv_lhs => rw [← hv]
    simp
  have hvim : v.im = ‖v‖ * Real.sin v.arg := by
    conv_lhs => rw [← hv]
    simp
  have hns : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  rw [hns, hure, huim, hvre, hvim, Real.cos_sub]
  have hcu := Real.cos_sq_add_sin_sq u.arg
  have hcv := Real.cos_sq_add_sin_sq v.arg
  nlinarith [hcu, hcv]

/-- Two points in the open disk of radius `2` whose arguments differ by at most `π / 3`
(mod `2π`) are at distance strictly less than `2`. -/
private lemma close_of_cos_ge_half {u v : ℂ} (hu0 : 0 ≤ ‖u‖) (hv0 : 0 ≤ ‖v‖)
    (hu2 : ‖u‖ < 2) (hv2 : ‖v‖ < 2) (hcos : (1 / 2 : ℝ) ≤ Real.cos (u.arg - v.arg)) :
    ‖u - v‖ ^ 2 < 4 := by
  rw [complex_norm_sub_sq]
  have hprod : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg hu0 hv0
  have h1 : ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) ≤
      ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u‖ * ‖v‖ := by
    nlinarith
  rcases le_total ‖u‖ ‖v‖ with hle | hle <;> nlinarith

/-- If `|α| ≤ π / 3`, then `1 / 2 ≤ cos α`. -/
private lemma half_le_cos_of_abs_le {α : ℝ} (hα : |α| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos α := by
  rw [← Real.cos_pi_div_three, ← Real.cos_abs α]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith [Real.pi_pos]) hα

/-- Six nonzero points inside the open disk of radius `2` cannot all be at pairwise
distance at least `2`. -/
private lemma no_six_separated_in_open_disk (z : Fin 6 → ℂ)
    (hlt : ∀ i, ‖z i‖ < 2)
    (hsep : ∀ i j, i ≠ j → 4 ≤ ‖z i - z j‖ ^ 2) : False := by
  classical
  let θ : Fin 6 → ℝ := fun i => (z i).arg
  have hθ_lo : ∀ i, -Real.pi < θ i := fun i => Complex.neg_pi_lt_arg (z i)
  have hθ_hi : ∀ i, θ i ≤ Real.pi := fun i => Complex.arg_le_pi (z i)
  let sec : Fin 6 → Fin 6 := fun i =>
    if θ i ≤ -2 * Real.pi / 3 then 0
    else if θ i ≤ -Real.pi / 3 then 1
    else if θ i ≤ 0 then 2
    else if θ i ≤ Real.pi / 3 then 3
    else if θ i ≤ 2 * Real.pi / 3 then 4
    else 5
  have kill_abs (i j : Fin 6) (hij : i ≠ j) (hgap : |θ i - θ j| ≤ Real.pi / 3) : False := by
    have h4 := hsep i j hij
    have hlt4 := close_of_cos_ge_half (norm_nonneg _) (norm_nonneg _) (hlt i) (hlt j)
      (half_le_cos_of_abs_le hgap)
    linarith
  by_cases hinj : Function.Injective sec
  · have hbij : Function.Bijective sec := (Finite.injective_iff_bijective).mp hinj
    let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective sec hbij
    let p : Fin 6 → Fin 6 := fun k => e.symm k
    have hp_sec : ∀ k : Fin 6, sec (p k) = k := fun k => e.apply_symm_apply k
    have hp_inj : Function.Injective p := e.symm.injective
    have hb0 : -Real.pi < θ (p 0) ∧ θ (p 0) ≤ -2 * Real.pi / 3 := by
      have hs := hp_sec 0
      simp only [sec] at hs
      refine ⟨hθ_lo (p 0), ?_⟩
      split_ifs at hs with h1 <;> first | exact h1 | exact absurd hs (by decide)
    have hb1 : -2 * Real.pi / 3 < θ (p 1) ∧ θ (p 1) ≤ -Real.pi / 3 := by
      have hs := hp_sec 1
      simp only [sec] at hs
      split_ifs at hs with h1 h2 <;> first | exact ⟨lt_of_not_ge h1, h2⟩ | exact absurd hs (by decide)
    have hb2 : -Real.pi / 3 < θ (p 2) ∧ θ (p 2) ≤ 0 := by
      have hs := hp_sec 2
      simp only [sec] at hs
      split_ifs at hs with h1 h2 h3 <;> first | exact ⟨lt_of_not_ge h2, h3⟩ | exact absurd hs (by decide)
    have hb3 : 0 < θ (p 3) ∧ θ (p 3) ≤ Real.pi / 3 := by
      have hs := hp_sec 3
      simp only [sec] at hs
      split_ifs at hs with h1 h2 h3 h4 <;> first | exact ⟨lt_of_not_ge h3, h4⟩ | exact absurd hs (by decide)
    have hb4 : Real.pi / 3 < θ (p 4) ∧ θ (p 4) ≤ 2 * Real.pi / 3 := by
      have hs := hp_sec 4
      simp only [sec] at hs
      split_ifs at hs with h1 h2 h3 h4 h5 <;> first | exact ⟨lt_of_not_ge h4, h5⟩ | exact absurd hs (by decide)
    have hb5 : 2 * Real.pi / 3 < θ (p 5) ∧ θ (p 5) ≤ Real.pi := by
      have hs := hp_sec 5
      simp only [sec] at hs
      split_ifs at hs with h1 h2 h3 h4 h5 <;> first | exact ⟨lt_of_not_ge h5, hθ_hi (p 5)⟩ | exact absurd hs (by decide)
    by_cases g0 : θ (p 1) - θ (p 0) ≤ Real.pi / 3
    · exact kill_abs (p 1) (p 0) (hp_inj.ne (by decide)) (abs_le.mpr ⟨by linarith, g0⟩)
    by_cases g1 : θ (p 2) - θ (p 1) ≤ Real.pi / 3
    · exact kill_abs (p 2) (p 1) (hp_inj.ne (by decide)) (abs_le.mpr ⟨by linarith, g1⟩)
    by_cases g2 : θ (p 3) - θ (p 2) ≤ Real.pi / 3
    · exact kill_abs (p 3) (p 2) (hp_inj.ne (by decide)) (abs_le.mpr ⟨by linarith, g2⟩)
    by_cases g3 : θ (p 4) - θ (p 3) ≤ Real.pi / 3
    · exact kill_abs (p 4) (p 3) (hp_inj.ne (by decide)) (abs_le.mpr ⟨by linarith, g3⟩)
    by_cases g4 : θ (p 5) - θ (p 4) ≤ Real.pi / 3
    · exact kill_abs (p 5) (p 4) (hp_inj.ne (by decide)) (abs_le.mpr ⟨by linarith, g4⟩)
    have g5 : θ (p 0) + 2 * Real.pi - θ (p 5) ≤ Real.pi / 3 := by linarith
    have g5_nn : 0 ≤ θ (p 0) + 2 * Real.pi - θ (p 5) := by linarith
    have hcos5 : (1 / 2 : ℝ) ≤ Real.cos (θ (p 0) - θ (p 5)) := by
      have hper : Real.cos (θ (p 0) - θ (p 5)) = Real.cos (θ (p 0) + 2 * Real.pi - θ (p 5)) := by
        rw [show θ (p 0) + 2 * Real.pi - θ (p 5) = (θ (p 0) - θ (p 5)) + 2 * Real.pi by ring,
          Real.cos_add_two_pi]
      rw [hper]
      exact half_le_cos_of_abs_le (abs_le.mpr ⟨by linarith, g5⟩)
    have h4 := hsep (p 0) (p 5) (hp_inj.ne (by decide))
    have hlt4 := close_of_cos_ge_half (norm_nonneg _) (norm_nonneg _) (hlt (p 0)) (hlt (p 5)) hcos5
    linarith
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, heq, hij⟩ := hinj
    apply kill_abs i j hij
    simp only [sec] at heq
    have hi_lo := hθ_lo i
    have hi_hi := hθ_hi i
    have hj_lo := hθ_lo j
    have hj_hi := hθ_hi j
    split_ifs at heq <;>
      first
      | exact absurd heq (by decide)
      | exact abs_le.mpr ⟨by linarith, by linarith⟩

end OMA.P_wp_erdos_oler_conjecture_R1_H3_R2_H1

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R2.H1 := by
  classical
  open OMA.S_wp_erdos_oler_conjecture OMA.R_wp_erdos_oler_conjecture_R1_H3_R2
    OMA.P_wp_erdos_oler_conjecture_R1_H3_R2_H1 in
  intro a ha hp
  obtain ⟨c, hdisk, hsep⟩ := hp
  set r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  by_contra hlt
  push Not at hlt
  -- One-third of the inset triangle height
  set h := (r * a - 6) / 6 with hh_def
  have hh_lt : h < r := by
    have := mul_lt_mul_of_pos_left hlt hr0
    rw [hh_def]
    nlinarith only [this, hr]
  -- Normalised distances to the three sides of the inset triangle (constant sum `3 * h`)
  let d₁ : Fin 9 → ℝ := fun i => c i 1 - 1
  let d₂ : Fin 9 → ℝ := fun i => (r * c i 0 - c i 1 - 2) / 2
  let d₃ : Fin 9 → ℝ := fun i => (r * a - 2 - c i 1 - r * c i 0) / 2
  have hd (i : Fin 9) : 0 ≤ d₁ i ∧ 0 ≤ d₂ i ∧ 0 ≤ d₃ i ∧ d₁ i + d₂ i + d₃ i = 3 * h := by
    obtain ⟨h1, h2, h3⟩ := center_halfplanes ha (hdisk i)
    refine ⟨by simp only [d₁]; linarith, by simp only [d₂]; linarith,
      by simp only [d₃]; linarith, by simp only [d₁, d₂, d₃, hh_def]; ring⟩
  have hh0 : 0 ≤ h := by
    obtain ⟨h1, h2, h3, h4⟩ := hd 0
    linarith
  have hh2 : h ^ 2 < 3 := by nlinarith only [hh_lt, hh0, hr]
  have key (i j : Fin 9) :
      3 * dist (c i) (c j) ^ 2 =
        4 * ((d₁ i - d₁ j) ^ 2 + (d₁ i - d₁ j) * (d₂ i - d₂ j) + (d₂ i - d₂ j) ^ 2) := by
    rw [plane_dist, Real.sq_sqrt (by positivity)]
    simp only [d₁, d₂]
    linear_combination (-(c i 0 - c j 0) ^ 2) * hr
  have cyc (x y z : ℝ) (hsum : x + y + z = 0) :
      x ^ 2 + x * y + y ^ 2 = y ^ 2 + y * z + z ^ 2 ∧
        x ^ 2 + x * y + y ^ 2 = z ^ 2 + z * x + x ^ 2 := by
    have hz : z = -x - y := by linarith
    subst hz
    constructor <;> ring
  have close (i j : Fin 9) (hij : i ≠ j)
      (hQ : (d₁ i - d₁ j) ^ 2 + (d₁ i - d₁ j) * (d₂ i - d₂ j) + (d₂ i - d₂ j) ^ 2 ≤ h ^ 2) :
      False := by
    have h2 : 2 ≤ dist (c i) (c j) := hsep i j hij
    have := key i j
    nlinarith only [this, hQ, hh2, h2]
  -- Three corner triangles of side `< 2` each hold at most one centre
  let C₁ : Finset (Fin 9) := Finset.univ.filter fun i => 2 * h ≤ d₁ i
  let C₂ : Finset (Fin 9) := Finset.univ.filter fun i => 2 * h ≤ d₂ i
  let C₃ : Finset (Fin 9) := Finset.univ.filter fun i => 2 * h ≤ d₃ i
  let Hex : Finset (Fin 9) := Finset.univ.filter fun i =>
    d₁ i < 2 * h ∧ d₂ i < 2 * h ∧ d₃ i < 2 * h
  have hC1 : C₁.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hij
    have hi' : 2 * h ≤ d₁ i := (Finset.mem_filter.mp hi).2
    have hj' : 2 * h ≤ d₁ j := (Finset.mem_filter.mp hj).2
    obtain ⟨a1, a2, a3, a4⟩ := hd i
    obtain ⟨b1, b2, b3, b4⟩ := hd j
    obtain ⟨cy1, _⟩ := cyc (d₁ i - d₁ j) (d₂ i - d₂ j) (d₃ i - d₃ j) (by linarith)
    exact close i j hij (by rw [cy1]; exact pair_bound a2 a3 b2 b3 (by linarith) (by linarith))
  have hC2 : C₂.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hij
    have hi' : 2 * h ≤ d₂ i := (Finset.mem_filter.mp hi).2
    have hj' : 2 * h ≤ d₂ j := (Finset.mem_filter.mp hj).2
    obtain ⟨a1, a2, a3, a4⟩ := hd i
    obtain ⟨b1, b2, b3, b4⟩ := hd j
    obtain ⟨_, cy2⟩ := cyc (d₁ i - d₁ j) (d₂ i - d₂ j) (d₃ i - d₃ j) (by linarith)
    exact close i j hij (by rw [cy2]; exact pair_bound a3 a1 b3 b1 (by linarith) (by linarith))
  have hC3 : C₃.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hij
    have hi' : 2 * h ≤ d₃ i := (Finset.mem_filter.mp hi).2
    have hj' : 2 * h ≤ d₃ j := (Finset.mem_filter.mp hj).2
    obtain ⟨a1, a2, a3, a4⟩ := hd i
    obtain ⟨b1, b2, b3, b4⟩ := hd j
    exact close i j hij (pair_bound a1 a2 b1 b2 (by linarith) (by linarith))
  -- At least six centres lie in the central regular hexagon `Hex`
  have hcover : (Finset.univ : Finset (Fin 9)) ⊆ C₁ ∪ C₂ ∪ C₃ ∪ Hex := by
    intro i _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, C₁, C₂, C₃, Hex]
    by_cases h1 : 2 * h ≤ d₁ i
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : 2 * h ≤ d₂ i
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : 2 * h ≤ d₃ i
        · exact Or.inl (Or.inr h3)
        · exact Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2, lt_of_not_ge h3⟩
  have hHex_card : 6 ≤ Hex.card := by
    have h9 : (Finset.univ : Finset (Fin 9)).card ≤ C₁.card + C₂.card + C₃.card + Hex.card := by
      calc
        (Finset.univ : Finset (Fin 9)).card ≤ (C₁ ∪ C₂ ∪ C₃ ∪ Hex).card :=
          Finset.card_le_card hcover
        _ ≤ (C₁ ∪ C₂ ∪ C₃).card + Hex.card := Finset.card_union_le _ _
        _ ≤ (C₁ ∪ C₂).card + C₃.card + Hex.card := by linarith [Finset.card_union_le (C₁ ∪ C₂) C₃]
        _ ≤ C₁.card + C₂.card + C₃.card + Hex.card := by linarith [Finset.card_union_le C₁ C₂]
    simp only [Finset.card_univ, Fintype.card_fin] at h9
    omega
  -- Every centre in `Hex` lies inside the open disk of radius `2` around `O = (a / 2, h + 1)`
  let zOf : Fin 9 → ℂ := fun i => ⟨c i 0 - a / 2, c i 1 - (h + 1)⟩
  have hz_lt : ∀ i ∈ Hex, ‖zOf i‖ < 2 := by
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    obtain ⟨h1, h2, h3, hsum⟩ := hd i
    set u₁ := d₁ i - h
    set u₂ := d₂ i - h
    set u₃ := d₃ i - h
    have hu_sum : u₁ + u₂ + u₃ = 0 := by dsimp [u₁, u₂, u₃]; linarith
    have hQ : u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 ≤ h ^ 2 :=
      form_le (abs_le.mpr ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩)
        (abs_le.mpr ⟨by dsimp [u₂]; linarith, by dsimp [u₂]; linarith⟩)
        (abs_le.mpr ⟨by dsimp [u₁, u₂]; linarith, by dsimp [u₁, u₂]; linarith⟩)
    have hrad : 3 * ((c i 0 - a / 2) ^ 2 + (c i 1 - (h + 1)) ^ 2) =
        4 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) := by
      dsimp [u₁, u₂, d₁, d₂, hh_def]
      linear_combination (-(c i 0 - a / 2) ^ 2) * hr
    have hns : ‖zOf i‖ ^ 2 = (c i 0 - a / 2) ^ 2 + (c i 1 - (h + 1)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [zOf, pow_two]
    have hsq4 : ‖zOf i‖ ^ 2 < 4 := by nlinarith only [hns, hrad, hQ, hh2]
    nlinarith [norm_nonneg (zOf i), hsq4]
  -- Extract 6 distinct indices from `Hex` and apply `no_six_separated_in_open_disk`
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hHex_card
  let emb : Fin 6 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
  refine no_six_separated_in_open_disk (fun k => zOf (emb k).1)
    (fun k => hz_lt (emb k).1 (hS_sub (emb k).2)) ?_
  intro k l hkl
  have hne : (emb k).1 ≠ (emb l).1 := fun heq => hkl (emb.injective (Subtype.ext heq))
  have hd2 : 2 ≤ dist (c (emb k).1) (c (emb l).1) := hsep _ _ hne
  have hdist_sq : dist (c (emb k).1) (c (emb l).1) ^ 2 =
      (c (emb k).1 0 - c (emb l).1 0) ^ 2 + (c (emb k).1 1 - c (emb l).1 1) ^ 2 := by
    rw [plane_dist, Real.sq_sqrt (by positivity)]
  have hz_diff : ‖zOf (emb k).1 - zOf (emb l).1‖ ^ 2 =
      (c (emb k).1 0 - c (emb l).1 0) ^ 2 + (c (emb k).1 1 - c (emb l).1 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, zOf]
    ring
  rw [hz_diff, ← hdist_sq]
  nlinarith
