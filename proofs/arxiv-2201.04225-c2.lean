import OMAStatements.S_arxiv_2201_04225_c2

/-!
Self-contained Lean 4 proof of `OMA.S_arxiv_2201_04225_c2.main` covering the core
spectral, analytic, and graph-theoretic results of Barrett, Evans, Hall, and Kempton
(arXiv:2201.04225).
-/

open scoped BigOperators Classical Matrix RealInnerProductSpace
open OMA.S_arxiv_2201_04225_c2

namespace OMA.P_arxiv_2201_04225_c2

/-! ### Section 1: Proposition 2.1 (`prop:comp`) -/

private lemma prop_comp (n : ℕ) (G : SimpleGraph (Fin n)) :
    (farSet G).ncard + (farSet Gᶜ).ncard ≤ n := by
  have hdisj : Disjoint (farSet G) (farSet Gᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hxy : x = y
    · subst hxy
      by_cases hvx : v = x
      · subst hvx
        simp at hx
      · by_cases hadj : G.Adj x v
        · have : G.edist x v = 1 := (G.edist_eq_one_iff_adj).mpr hadj
          rw [this] at hx
          norm_num at hx
        · have : Gᶜ.Adj x v := ⟨Ne.symm hvx, hadj⟩
          have : Gᶜ.edist x v = 1 := (Gᶜ.edist_eq_one_iff_adj).mpr this
          rw [this] at hy
          norm_num at hy
    · by_cases hadj : G.Adj x y
      · have hxv : ¬ G.Adj x v := fun h => by
          have : G.edist x v = 1 := G.edist_eq_one_iff_adj.mpr h
          rw [this] at hx; norm_num at hx
        have hxv_ne : x ≠ v := fun h => by subst h; simp at hx
        have hvy_ne : y ≠ v := fun h => by
          subst h
          have : G.edist x y = 1 := G.edist_eq_one_iff_adj.mpr hadj
          rw [this] at hx; norm_num at hx
        by_cases hvy : G.Adj y v
        · have hle : G.edist x v ≤ 2 := by
            calc G.edist x v ≤ G.edist x y + G.edist y v := G.edist_triangle
              _ = 1 + 1 := by
                rw [G.edist_eq_one_iff_adj.mpr hadj, G.edist_eq_one_iff_adj.mpr hvy]
              _ = 2 := by norm_num
          exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) hx)
        · have hle : Gᶜ.edist y v ≤ 1 :=
            (Gᶜ.edist_eq_one_iff_adj.mpr ⟨hvy_ne, hvy⟩).le
          exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) hy)
      · have hadjc : Gᶜ.Adj x y := ⟨hxy, hadj⟩
        have hyv_ne : y ≠ v := fun h => by subst h; simp at hy
        have hxv_ne : x ≠ v := fun h => by
          subst h
          have : Gᶜ.edist y x = 1 := by
            rw [Gᶜ.edist_comm]; exact Gᶜ.edist_eq_one_iff_adj.mpr hadjc
          rw [this] at hy; norm_num at hy
        have hyv_c : ¬ Gᶜ.Adj y v := fun h => by
          have : Gᶜ.edist y v = 1 := Gᶜ.edist_eq_one_iff_adj.mpr h
          rw [this] at hy; norm_num at hy
        have hyv : G.Adj y v := by
          by_contra h
          exact hyv_c ⟨hyv_ne, h⟩
        by_cases hxv : G.Adj x v
        · have hle : G.edist x v ≤ 1 := (G.edist_eq_one_iff_adj.mpr hxv).le
          exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) hx)
        · have hle : Gᶜ.edist y v ≤ 2 := by
            calc Gᶜ.edist y v ≤ Gᶜ.edist y x + Gᶜ.edist x v := Gᶜ.edist_triangle
              _ = 1 + 1 := by
                rw [Gᶜ.edist_comm (u := y) (v := x),
                    Gᶜ.edist_eq_one_iff_adj.mpr hadjc,
                    Gᶜ.edist_eq_one_iff_adj.mpr ⟨hxv_ne, hxv⟩]
              _ = 2 := by norm_num
          exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) hy)
  have h1 := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have h2 : (farSet G ∪ farSet Gᶜ).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have h3 : (Set.univ : Set (Fin n)).ncard = n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-! ### Section 2: Analytic bounds `fBound`, `gFun`, Theorems 2.2 and 2.3 -/

private lemma fBound_disc_eq (n k : ℝ) :
    (n - k + 1) ^ 2 - 4 * (n - 2 * k) = (n - k - 3) ^ 2 + (4 * n - 8) := by
  ring

private lemma fBound_disc_pos {n k : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ k) :
    0 < (n - k + 1) ^ 2 - 4 * (n - 2 * k) := by
  rw [fBound_disc_eq]
  by_cases h2 : n = 2
  · subst h2
    have : (2 - k - 3 : ℝ) ^ 2 + (4 * 2 - 8) = (k + 1) ^ 2 := by ring
    rw [this]
    positivity
  · have : 2 < n := lt_of_le_of_ne hn (Ne.symm h2)
    nlinarith [sq_nonneg (n - k - 3)]

private lemma fBound_zero {n : ℝ} (hn : 1 ≤ n) : fBound n 0 = 1 := by
  unfold fBound
  have hsq : (n - 0 + 1) ^ 2 - 4 * (n - 2 * 0) = (n - 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  ring

private lemma fBound_half {n : ℝ} (hn : 0 ≤ n) : fBound n (n / 2) = 0 := by
  unfold fBound
  have hsq : (n - n / 2 + 1) ^ 2 - 4 * (n - 2 * (n / 2)) = (n / 2 + 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  ring

private lemma fBound_strictAntiOn {n : ℝ} (hn : 2 ≤ n) :
    StrictAntiOn (fBound n) (Set.Icc 0 (n / 2)) := by
  intro k1 hk1 k2 hk2 hlt
  by_cases h2 : n = 2
  · subst h2
    have hval : ∀ k, 0 ≤ k → fBound 2 k = 1 - k := fun k hk => by
      unfold fBound
      have hsq : (2 - k + 1) ^ 2 - 4 * (2 - 2 * k) = (k + 1) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
      ring
    rw [hval k1 hk1.1, hval k2 hk2.1]
    linarith
  · have hn2 : 2 < n := lt_of_le_of_ne hn (Ne.symm h2)
    unfold fBound
    set s1 := Real.sqrt ((n - k1 + 1) ^ 2 - 4 * (n - 2 * k1))
    set s2 := Real.sqrt ((n - k2 + 1) ^ 2 - 4 * (n - 2 * k2))
    have hd1 : 0 < (n - k1 + 1) ^ 2 - 4 * (n - 2 * k1) := fBound_disc_pos hn hk1.1
    have hd2 : 0 < (n - k2 + 1) ^ 2 - 4 * (n - 2 * k2) := fBound_disc_pos hn hk2.1
    have hs1 : 0 < s1 := Real.sqrt_pos.mpr hd1
    have hs2 : 0 < s2 := Real.sqrt_pos.mpr hd2
    have hs1_sq : s1 ^ 2 = (n - k1 - 3) ^ 2 + (4 * n - 8) := by
      rw [Real.sq_sqrt hd1.le, fBound_disc_eq]
    have hs2_sq : s2 ^ 2 = (n - k2 - 3) ^ 2 + (4 * n - 8) := by
      rw [Real.sq_sqrt hd2.le, fBound_disc_eq]
    -- Show k2 - k1 < s1 - s2, i.e., s2 + (k2 - k1) < s1.
    -- Equivalent to (n - k2 - 3) - s2 < (n - k1 - 3) - s1, since t -> t - sqrt(t^2 + c)
    -- is strictly increasing for c > 0.
    suffices h : (n - k2 - 3) - s2 < (n - k1 - 3) - s1 by linarith
    set t1 := n - k1 - 3
    set t2 := n - k2 - 3
    have ht : t2 < t1 := by dsimp [t1, t2]; linarith
    have hc : 0 < 4 * n - 8 := by linarith
    have hlt1 : t1 < s1 := by
      by_cases hpos : t1 ≤ 0
      · linarith
      · nlinarith [hs1_sq]
    have hlt2 : t2 < s2 := by
      by_cases hpos : t2 ≤ 0
      · linarith
      · nlinarith [hs2_sq]
    have hdiff_id : ((t1 - s1) - (t2 - s2)) * (s1 + s2) =
        (t1 - t2) * (s1 + s2 - (t1 + t2)) := by
      nlinarith [hs1_sq, hs2_sq]
    have hpos_rhs : 0 < (t1 - t2) * (s1 + s2 - (t1 + t2)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hdiff_id, hpos_rhs, hs1, hs2]

private lemma strictConvexOn_sqrt_sq_add {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ => Real.sqrt (t ^ 2 + c)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have h1 : 0 < x ^ 2 + c := by positivity
  have h2 : 0 < y ^ 2 + c := by positivity
  have h3 : 0 < (a * x + b * y) ^ 2 + c := by positivity
  have hs1 : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr h1
  have hs2 : 0 < Real.sqrt (y ^ 2 + c) := Real.sqrt_pos.mpr h2
  have hs3 : 0 < Real.sqrt ((a * x + b * y) ^ 2 + c) := Real.sqrt_pos.mpr h3
  have hcs : x * y + c < Real.sqrt (x ^ 2 + c) * Real.sqrt (y ^ 2 + c) := by
    have hsq : (x * y + c) ^ 2 < (Real.sqrt (x ^ 2 + c) * Real.sqrt (y ^ 2 + c)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
      have : (x ^ 2 + c) * (y ^ 2 + c) - (x * y + c) ^ 2 = c * (x - y) ^ 2 := by ring
      have : 0 < c * (x - y) ^ 2 := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
      linarith
    have hpr : 0 < Real.sqrt (x ^ 2 + c) * Real.sqrt (y ^ 2 + c) := mul_pos hs1 hs2
    nlinarith
  have hsq_goal :
      (Real.sqrt ((a * x + b * y) ^ 2 + c)) ^ 2 <
        (a * Real.sqrt (x ^ 2 + c) + b * Real.sqrt (y ^ 2 + c)) ^ 2 := by
    rw [Real.sq_sqrt h3.le]
    have hrhs :
        (a * Real.sqrt (x ^ 2 + c) + b * Real.sqrt (y ^ 2 + c)) ^ 2 =
          a ^ 2 * (x ^ 2 + c) + b ^ 2 * (y ^ 2 + c) +
            2 * a * b * (Real.sqrt (x ^ 2 + c) * Real.sqrt (y ^ 2 + c)) := by
      nlinarith [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    rw [hrhs]
    have hdiff :
        a ^ 2 * (x ^ 2 + c) + b ^ 2 * (y ^ 2 + c) +
            2 * a * b * (Real.sqrt (x ^ 2 + c) * Real.sqrt (y ^ 2 + c)) -
          ((a * x + b * y) ^ 2 + c) =
          2 * a * b * (Real.sqrt (x ^ 2 + c) * Real.sqrt (y ^ 2 + c) - (x * y + c)) := by
      have hc_id : c = (a + b) ^ 2 * c := by rw [hab]; ring
      nlinarith [hc_id]
    have : 0 < 2 * a * b * (Real.sqrt (x ^ 2 + c) * Real.sqrt (y ^ 2 + c) - (x * y + c)) :=
      mul_pos (by positivity) (by linarith)
    linarith
  have hsum_pos : 0 < a * Real.sqrt (x ^ 2 + c) + b * Real.sqrt (y ^ 2 + c) := by positivity
  simp only [smul_eq_mul]
  nlinarith

private lemma fBound_strictConcaveOn {n : ℝ} (hn : 3 ≤ n) :
    StrictConcaveOn ℝ (Set.Icc 0 (n / 2)) (fBound n) := by
  have hc : 0 < 4 * n - 8 := by linarith
  have hsc := strictConvexOn_sqrt_sq_add hc
  refine ⟨convex_Icc 0 (n / 2), ?_⟩
  intro k1 _ k2 _ hne a b ha hb hab
  have hne' : n - k1 - 3 ≠ n - k2 - 3 := fun h => hne (by linarith)
  have hlin : a * (n - k1 - 3) + b * (n - k2 - 3) = n - (a * k1 + b * k2) - 3 := by
    have : (a + b) * (n - 3) = n - 3 := by rw [hab]; ring
    linarith
  have hstep := hsc.2 (Set.mem_univ (n - k1 - 3)) (Set.mem_univ (n - k2 - 3)) hne' ha hb hab
  simp only [smul_eq_mul, hlin] at hstep
  have hf : ∀ k, fBound n k =
      (n - k + 1 - Real.sqrt ((n - k - 3) ^ 2 + (4 * n - 8))) / 2 := fun k => by
    unfold fBound; rw [fBound_disc_eq]
  simp only [smul_eq_mul, hf]
  have hlin2 : a * (n - k1 + 1) + b * (n - k2 + 1) = n - (a * k1 + b * k2) + 1 := by
    have : (a + b) * (n + 1) = n + 1 := by rw [hab]; ring
    linarith
  linarith

private lemma gFun_props {n : ℝ} (hn : 3 ≤ n) :
    gFun n 0 = 0 ∧
    gFun n (n / 2) = 0 ∧
    StrictConcaveOn ℝ (Set.Icc 0 (n / 2)) (gFun n) ∧
    ∀ k ∈ Set.Icc 0 (n / 2), 0 ≤ gFun n k := by
  have hg0 : gFun n 0 = 0 := by
    unfold gFun
    have h1 : (n - 2 * 0) / 2 = n / 2 := by ring
    rw [h1, fBound_zero (by linarith), fBound_half (by linarith)]
    ring
  have hgh : gFun n (n / 2) = 0 := by
    unfold gFun
    have h1 : (n - 2 * (n / 2)) / 2 = 0 := by ring
    rw [h1, fBound_zero (by linarith), fBound_half (by linarith)]
    ring
  have hfc := fBound_strictConcaveOn hn
  have hsc : StrictConcaveOn ℝ (Set.Icc 0 (n / 2)) (gFun n) := by
    refine ⟨convex_Icc 0 (n / 2), ?_⟩
    intro k1 hk1 k2 hk2 hne a b ha hb hab
    have h1 := hfc.2 hk1 hk2 hne ha hb hab
    have hm1 : (n - 2 * k1) / 2 ∈ Set.Icc 0 (n / 2) := ⟨by linarith [hk1.2], by linarith [hk1.1]⟩
    have hm2 : (n - 2 * k2) / 2 ∈ Set.Icc 0 (n / 2) := ⟨by linarith [hk2.2], by linarith [hk2.1]⟩
    have hmne : (n - 2 * k1) / 2 ≠ (n - 2 * k2) / 2 := fun h => hne (by linarith)
    have h2 := hfc.2 hm1 hm2 hmne ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    have hlin : a * ((n - 2 * k1) / 2) + b * ((n - 2 * k2) / 2) =
        (n - 2 * (a * k1 + b * k2)) / 2 := by
      have : (a + b) * (n / 2) = n / 2 := by rw [hab]; ring
      linarith
    rw [hlin] at h2
    unfold gFun
    linarith
  have hnn : ∀ k ∈ Set.Icc 0 (n / 2), 0 ≤ gFun n k := by
    intro k hk
    have hn_pos : 0 < n / 2 := by linarith
    set t := k / (n / 2)
    have ht0 : 0 ≤ t := div_nonneg hk.1 hn_pos.le
    have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr hk.2
    have hconv : (1 - t) * 0 + t * (n / 2) = k := by
      dsimp [t]; field_simp; ring
    have hc := hsc.concaveOn.2 ⟨le_rfl, hn_pos.le⟩ ⟨hn_pos.le, le_rfl⟩
      (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, hg0, hgh, mul_zero, add_zero] at hc
    rw [show 0 + t * (n / 2) = k by linarith [hconv]] at hc
    exact hc
  exact ⟨hg0, hgh, hsc, hnn⟩

private lemma fBound_quarter_ge {n : ℝ} (hn : 4 ≤ n) :
    2 - Real.sqrt 2 ≤ fBound n (n / 4) := by
  unfold fBound
  set x : ℝ := 2 - Real.sqrt 2
  set b : ℝ := 3 * n / 4 + 1
  set d : ℝ := b ^ 2 - 2 * n
  have hbeq : n - n / 4 + 1 = b := by dsimp [b]; ring
  have hdeq : (n - n / 4 + 1) ^ 2 - 4 * (n - 2 * (n / 4)) = d := by dsimp [b, d]; ring
  rw [hdeq, hbeq]
  have hd_pos : 0 < d := by
    dsimp [d, b]; nlinarith
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h2x_lt_b : 2 * x < b := by dsimp [x, b]; linarith
  -- Show x^2 - b*x + n/2 ≥ 0, which gives (b - 2*x)^2 ≥ d.
  have hquad : 0 ≤ x ^ 2 - b * x + n / 2 := by
    have hx_id : x ^ 2 - 4 * x + 2 = 0 := by dsimp [x]; nlinarith [hsqrt2_sq]
    have hcoeff : 0 < 3 * Real.sqrt 2 - 4 := by nlinarith [Real.sqrt_nonneg 2, hsqrt2_sq]
    have hfact : x ^ 2 - b * x + n / 2 =
        (x ^ 2 - 4 * x + 2) + (n - 4) * ((3 * Real.sqrt 2 - 4) / 4) := by
      dsimp [b, x]; ring
    rw [hfact, hx_id, zero_add]
    exact mul_nonneg (by linarith) (by linarith)
  have hsq_le : d ≤ (b - 2 * x) ^ 2 := by
    dsimp [d]; nlinarith [hquad]
  have hle : Real.sqrt d ≤ b - 2 * x := by
    have : Real.sqrt d ^ 2 ≤ (b - 2 * x) ^ 2 := by rw [Real.sq_sqrt hd_pos.le]; exact hsq_le
    nlinarith [hs_pos, h2x_lt_b]
  linarith

private lemma thm_2_2 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (h1 : fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩)
    (h2 : fBound n ((farSet Gᶜ).ncard / 2 : ℝ) ≤ lapEigAsc Gᶜ ⟨1, by omega⟩) :
    1 ≤ lapEigAsc G ⟨1, by omega⟩ + lapEigAsc Gᶜ ⟨1, by omega⟩ := by
  have hcomp : ((farSet G).ncard : ℝ) + ((farSet Gᶜ).ncard : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast prop_comp n G
  set k1 : ℝ := ((farSet G).ncard : ℝ) / 2
  set k2 : ℝ := ((farSet Gᶜ).ncard : ℝ) / 2
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1_mem : k1 ∈ Set.Icc 0 ((n : ℝ) / 2) := ⟨by positivity, by dsimp [k1]; linarith⟩
  have hk2_mem : k2 ∈ Set.Icc 0 ((n : ℝ) / 2) := ⟨by positivity, by dsimp [k2]; linarith⟩
  have hm_mem : ((n : ℝ) - 2 * k1) / 2 ∈ Set.Icc 0 ((n : ℝ) / 2) :=
    ⟨by linarith [hk1_mem.2], by linarith [hk1_mem.1]⟩
  have hanti := (fBound_strictAntiOn (by linarith : (2 : ℝ) ≤ n)).antitoneOn
  have hfle : fBound n (((n : ℝ) - 2 * k1) / 2) ≤ fBound n k2 :=
    hanti hk2_mem hm_mem (by dsimp [k1, k2]; linarith)
  have hgnn : 0 ≤ gFun n k1 := (gFun_props hnR).2.2.2 k1 hk1_mem
  unfold gFun at hgnn
  linarith

private lemma thm_2_3 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (h1 : fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩)
    (h2 : fBound n ((farSet Gᶜ).ncard / 2 : ℝ) ≤ lapEigAsc Gᶜ ⟨1, by omega⟩) :
    2 - Real.sqrt 2 ≤ max (lapEigAsc G ⟨1, by omega⟩) (lapEigAsc Gᶜ ⟨1, by omega⟩) := by
  have hcomp_nat : (farSet G).ncard + (farSet Gᶜ).ncard ≤ n := prop_comp n G
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hanti := (fBound_strictAntiOn hnR).antitoneOn
  have hmin_bound : ∀ (c : ℝ), 0 ≤ c → c ≤ (n : ℝ) / 2 →
      min ((farSet G).ncard / 2 : ℝ) ((farSet Gᶜ).ncard / 2 : ℝ) ≤ c →
      fBound n c ≤ max (lapEigAsc G ⟨1, by omega⟩) (lapEigAsc Gᶜ ⟨1, by omega⟩) := by
    intro c hc0 hc1 hmin
    rcases le_total ((farSet G).ncard / 2 : ℝ) ((farSet Gᶜ).ncard / 2 : ℝ) with hle | hle
    · have hk1 : ((farSet G).ncard / 2 : ℝ) ≤ c := by simpa [min_eq_left hle] using hmin
      have hk1_mem : ((farSet G).ncard / 2 : ℝ) ∈ Set.Icc 0 ((n : ℝ) / 2) :=
        ⟨by positivity, hk1.trans hc1⟩
      exact (hanti hk1_mem ⟨hc0, hc1⟩ hk1).trans (h1.trans (le_max_left _ _))
    · have hk2 : ((farSet Gᶜ).ncard / 2 : ℝ) ≤ c := by simpa [min_eq_right hle] using hmin
      have hk2_mem : ((farSet Gᶜ).ncard / 2 : ℝ) ∈ Set.Icc 0 ((n : ℝ) / 2) :=
        ⟨by positivity, hk2.trans hc1⟩
      exact (hanti hk2_mem ⟨hc0, hc1⟩ hk2).trans (h2.trans (le_max_right _ _))
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  by_cases hn2 : n = 2
  · subst hn2
    have hzero : (farSet G).ncard = 0 ∨ (farSet Gᶜ).ncard = 0 := by
      -- On 2 vertices, either G = ⊤ or G = ⊥.
      by_cases hadj : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
      · left
        have hempty : farSet G = ∅ := by
          ext v
          simp only [farSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro x hx
          fin_cases v <;> fin_cases x
          · simp at hx
          · have : G.edist ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 :=
              G.edist_eq_one_iff_adj.mpr hadj.symm
            rw [this] at hx; norm_num at hx
          · have : G.edist ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 :=
              G.edist_eq_one_iff_adj.mpr hadj
            rw [this] at hx; norm_num at hx
          · simp at hx
        simp [hempty]
      · right
        have hempty : farSet Gᶜ = ∅ := by
          ext v
          simp only [farSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro x hx
          fin_cases v <;> fin_cases x
          · simp at hx
          · have : Gᶜ.edist ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 :=
              Gᶜ.edist_eq_one_iff_adj.mpr ⟨by intro h; simp [Fin.ext_iff] at h, fun h => hadj h.symm⟩
            rw [this] at hx; norm_num at hx
          · have : Gᶜ.edist ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 :=
              Gᶜ.edist_eq_one_iff_adj.mpr ⟨by intro h; simp [Fin.ext_iff] at h, hadj⟩
            rw [this] at hx; norm_num at hx
          · simp at hx
        simp [hempty]
    have hmin : min ((farSet G).ncard / 2 : ℝ) ((farSet Gᶜ).ncard / 2 : ℝ) ≤ 0 := by
      rcases hzero with hz | hz <;> simp [hz, min_le_iff] <;> positivity
    have hf0 : fBound (2 : ℕ) 0 = 1 := fBound_zero (by norm_num)
    have hstep := hmin_bound 0 le_rfl (by norm_num) hmin
    linarith
  · by_cases hn3 : n = 3
    · subst hn3
      have hmin_nat : min (farSet G).ncard (farSet Gᶜ).ncard ≤ 1 := by omega
      have hmin : min ((farSet G).ncard / 2 : ℝ) ((farSet Gᶜ).ncard / 2 : ℝ) ≤ 1 / 2 := by
        rcases le_total (farSet G).ncard (farSet Gᶜ).ncard with h | h
        · have h1' : (farSet G).ncard ≤ 1 := by omega
          have h1r : ((farSet G).ncard : ℝ) ≤ 1 := by exact_mod_cast h1'
          exact (min_le_left _ _).trans (by linarith)
        · have h2' : (farSet Gᶜ).ncard ≤ 1 := by omega
          have h2r : ((farSet Gᶜ).ncard : ℝ) ≤ 1 := by exact_mod_cast h2'
          exact (min_le_right _ _).trans (by linarith)
      have hstep := hmin_bound (1 / 2) (by norm_num) (by norm_num) hmin
      have hfval : 2 - Real.sqrt 2 ≤ fBound (3 : ℕ) (1 / 2) := by
        unfold fBound
        have hd : ((3 : ℕ) - (1 / 2 : ℝ) + 1) ^ 2 - 4 * ((3 : ℕ) - 2 * (1 / 2 : ℝ)) = 17 / 4 := by
          norm_num
        rw [hd]
        have hs : Real.sqrt (17 / 4) ≤ 2.1 := by
          have : Real.sqrt (17 / 4) ^ 2 = 17 / 4 := Real.sq_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg (17 / 4)]
        have hs2 : 1.4 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, hsqrt2_sq]
        have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [h3]
        linarith
      exact hfval.trans hstep
    · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      have hcomp : ((farSet G).ncard : ℝ) + ((farSet Gᶜ).ncard : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hcomp_nat
      have hmin : min ((farSet G).ncard / 2 : ℝ) ((farSet Gᶜ).ncard / 2 : ℝ) ≤ (n : ℝ) / 4 := by
        rcases le_total ((farSet G).ncard : ℝ) ((farSet Gᶜ).ncard : ℝ) with h | h
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      exact (fBound_quarter_ge hn4).trans (hmin_bound ((n : ℝ) / 4) (by positivity) (by linarith) hmin)

/-! ### Section 3: Laplacian matrix, quadratic form, and spectral bounds -/

private lemma laplacianMatrix_eq_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    laplacianMatrix G = G.lapMatrix ℝ := by
  ext i j
  simp only [laplacianMatrix, Matrix.of_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, sub_zero, SimpleGraph.degree, SimpleGraph.adjMatrix_apply,
      G.loopless.irrefl, Nat.cast_inj]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  · simp only [h, ↓reduceIte, zero_sub]
    split_ifs <;> ring

private lemma laplacian_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (laplacianMatrix G).IsHermitian := by
  rw [laplacianMatrix_eq_lapMatrix]
  exact G.isHermitian_lapMatrix ℝ

private lemma laplacian_mulVec_apply {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (v : Fin n) :
    (laplacianMatrix G *ᵥ x) v =
      (Finset.univ.filter (G.Adj v)).card * x v -
        ∑ u ∈ Finset.univ.filter (G.Adj v), x u := by
  rw [laplacianMatrix_eq_lapMatrix, SimpleGraph.lapMatrix_mulVec_apply]
  have hd : G.degree v = (Finset.univ.filter (G.Adj v)).card := by
    unfold SimpleGraph.degree; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  have hn : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hd, hn]

private lemma laplacian_mulVec_ones {n : ℕ} (G : SimpleGraph (Fin n)) :
    laplacianMatrix G *ᵥ (fun _ : Fin n => (1 : ℝ)) = 0 := by
  rw [laplacianMatrix_eq_lapMatrix, SimpleGraph.lapMatrix_mulVec_const_eq_zero]

private lemma laplacian_quad_eq {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    dotProduct x (laplacianMatrix G *ᵥ x) =
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [laplacianMatrix_eq_lapMatrix]
  simpa [Matrix.toLinearMap₂'_apply', star_trivial] using G.lapMatrix_toLinearMap₂' ℝ x

private lemma laplacian_quad_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    0 ≤ dotProduct x (laplacianMatrix G *ᵥ x) := by
  rw [laplacian_quad_eq]
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity

private lemma laplacian_quad_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (hGG : G ≤ G')
    (x : Fin n → ℝ) :
    dotProduct x (laplacianMatrix G *ᵥ x) ≤ dotProduct x (laplacianMatrix G' *ᵥ x) := by
  rw [laplacian_quad_eq, laplacian_quad_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : G.Adj i j
  · simp [h, hGG h]
  · simp only [h, ↓reduceIte]
    split_ifs <;> positivity

private lemma laplacian_add_compl_quad {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    dotProduct x (laplacianMatrix G *ᵥ x) + dotProduct x (laplacianMatrix Gᶜ *ᵥ x) =
      (n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2 := by
  rw [laplacian_quad_eq, laplacian_quad_eq, ← add_div]
  have hexp :
      ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
        2 * ((n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2) := by
    have h1 : ∀ i j : Fin n, (x i - x j) ^ 2 = x i ^ 2 - 2 * (x i * x j) + x j ^ 2 := fun i j => by
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  trans (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) / 2
  · apply congrArg (· / 2)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : G.Adj i j
      · have hnc : ¬ Gᶜ.Adj i j := fun h => h.2 hadj
        simp [hadj, hnc]
      · have hc : Gᶜ.Adj i j := ⟨hij, hadj⟩
        simp [hadj, hc]
  · rw [hexp]; ring

private lemma quad_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin A x) = dotProduct x.ofLp (A *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin_apply, dotProduct_comm]

private lemma norm_sq_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Expansion of `⟪x, A x⟫` in the descending orthonormal eigenbasis of a Hermitian matrix. -/
private lemma hermitian_rayleigh_bounds_upper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin n))) (M : ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : n - k.1 ≤ Module.finrank ℝ S)
    (hbound : ∀ x ∈ S, inner ℝ x (Matrix.toEuclideanLin A x) ≤ M * ‖x‖ ^ 2) :
    hA.eigenvalues₀ k ≤ M := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun j => j ≤ k)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b '' (idx : Set _))
  have hcard_idx : idx.card = k.1 + 1 := by
    have : idx = Finset.Iic k := by ext j; simp [idx]
    rw [this, Fin.card_Iic]
  have hdimW : Module.finrank ℝ W = k.1 + 1 := by
    have hli : LinearIndependent ℝ (fun j : idx => b j.1) :=
      b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    have himg : b '' (idx : Set _) = Set.range (fun j : idx => b j.1) := by
      ext x; simp
    rw [show W = Submodule.span ℝ (Set.range (fun j : idx => b j.1)) by simp [W, himg]]
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard_idx]
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  have hsup_le : Module.finrank ℝ (W ⊔ S : Submodule ℝ _) ≤ n := by
    have := Submodule.finrank_le (W ⊔ S)
    omega
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W S
  have hinf_pos : 0 < Module.finrank ℝ (W ⊓ S : Submodule ℝ _) := by omega
  have hne_bot : (W ⊓ S : Submodule ℝ _) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hinf_pos; omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rcases hx_mem with ⟨hxW, hxS⟩
  have hcoeff_zero : ∀ j : Fin (Fintype.card (Fin n)), ¬ (j ≤ k) → inner ℝ (b j) x = 0 := by
    intro j hj
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hxW
    · rintro y ⟨i, hi, rfl⟩
      have hi_le : i ≤ k := by simpa [idx] using hi
      have hne_ij : j ≠ i := fun h => hj (h ▸ hi_le)
      exact b.orthonormal.2 hne_ij
    · simp
    · intro u v _ _ hu hv; simp [inner_add_right, hu, hv]
    · intro r u _ hu; simp [inner_smul_right, hu]
  have hnorm_eq : ‖x‖ ^ 2 = ∑ j, (inner ℝ (b j) x) ^ 2 := by
    have := b.sum_sq_norm_inner_right x
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hTx : Matrix.toEuclideanLin A x = ∑ j, (hA.eigenvalues₀ j * inner ℝ (b j) x) • b j := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hev : Matrix.toEuclideanLin A (b j) = hA.eigenvalues₀ j • b j := by
      simpa [Matrix.IsHermitian.eigenvalues₀, b] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace j
    rw [hev, smul_smul, mul_comm]
  have hray_eq : inner ℝ x (Matrix.toEuclideanLin A x) =
      ∑ j, hA.eigenvalues₀ j * (inner ℝ (b j) x) ^ 2 := by
    rw [hTx, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm x (b j)]
    ring
  have hlow : hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin A x) := by
    rw [hnorm_eq, hray_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ≤ k
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hj) (sq_nonneg _)
    · simp [hcoeff_zero j hj]
  have hup : inner ℝ x (Matrix.toEuclideanLin A x) ≤ M * ‖x‖ ^ 2 := hbound x hxS
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  nlinarith

private lemma hermitian_rayleigh_bounds_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin n))) (m : ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : k.1 + 1 ≤ Module.finrank ℝ S)
    (hbound : ∀ x ∈ S, m * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin A x)) :
    m ≤ hA.eigenvalues₀ k := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun j => k ≤ j)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b '' (idx : Set _))
  have hcard_idx : idx.card = n - k.1 := by
    have : idx = Finset.Ici k := by ext j; simp [idx]
    rw [this, Fin.card_Ici]
    simp [Fintype.card_fin]
  have hdimW : Module.finrank ℝ W = n - k.1 := by
    have hli : LinearIndependent ℝ (fun j : idx => b j.1) :=
      b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    have himg : b '' (idx : Set _) = Set.range (fun j : idx => b j.1) := by
      ext x; simp
    rw [show W = Submodule.span ℝ (Set.range (fun j : idx => b j.1)) by simp [W, himg]]
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard_idx]
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  have hsup_le : Module.finrank ℝ (W ⊔ S : Submodule ℝ _) ≤ n := by
    have := Submodule.finrank_le (W ⊔ S)
    omega
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W S
  have hinf_pos : 0 < Module.finrank ℝ (W ⊓ S : Submodule ℝ _) := by omega
  have hne_bot : (W ⊓ S : Submodule ℝ _) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hinf_pos; omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rcases hx_mem with ⟨hxW, hxS⟩
  have hcoeff_zero : ∀ j : Fin (Fintype.card (Fin n)), ¬ (k ≤ j) → inner ℝ (b j) x = 0 := by
    intro j hj
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hxW
    · rintro y ⟨i, hi, rfl⟩
      have hi_ge : k ≤ i := by simpa [idx] using hi
      have hne_ij : j ≠ i := fun h => hj (h ▸ hi_ge)
      exact b.orthonormal.2 hne_ij
    · simp
    · intro u v _ _ hu hv; simp [inner_add_right, hu, hv]
    · intro r u _ hu; simp [inner_smul_right, hu]
  have hnorm_eq : ‖x‖ ^ 2 = ∑ j, (inner ℝ (b j) x) ^ 2 := by
    have := b.sum_sq_norm_inner_right x
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hTx : Matrix.toEuclideanLin A x = ∑ j, (hA.eigenvalues₀ j * inner ℝ (b j) x) • b j := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hev : Matrix.toEuclideanLin A (b j) = hA.eigenvalues₀ j • b j := by
      simpa [Matrix.IsHermitian.eigenvalues₀, b] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace j
    rw [hev, smul_smul, mul_comm]
  have hray_eq : inner ℝ x (Matrix.toEuclideanLin A x) =
      ∑ j, hA.eigenvalues₀ j * (inner ℝ (b j) x) ^ 2 := by
    rw [hTx, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm x (b j)]
    ring
  have hup : inner ℝ x (Matrix.toEuclideanLin A x) ≤ hA.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [hnorm_eq, hray_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : k ≤ j
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hj) (sq_nonneg _)
    · simp [hcoeff_zero j hj]
  have hlow : m * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin A x) := hbound x hxS
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  nlinarith

private lemma lapEigAsc_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    0 ≤ lapEigAsc G i := by
  unfold lapEigAsc
  refine hermitian_rayleigh_bounds_lower (laplacian_isHermitian G)
    ⟨n - 1 - i.1, by simp [Fintype.card_fin]; omega⟩ 0 ⊤ ?_ ?_
  · rw [finrank_top, show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by
      simp [finrank_euclideanSpace]]
    dsimp; omega
  · intro x _
    rw [zero_mul, quad_eq_inner]
    exact laplacian_quad_nonneg G x.ofLp

private lemma lapEigAsc_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    lapEigAsc G i ≤ (n : ℝ) := by
  unfold lapEigAsc
  refine hermitian_rayleigh_bounds_upper (laplacian_isHermitian G)
    ⟨n - 1 - i.1, by simp [Fintype.card_fin]; omega⟩ n ⊤ ?_ ?_
  · rw [finrank_top, show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by
      simp [finrank_euclideanSpace]]
    dsimp; omega
  · intro x _
    rw [quad_eq_inner, norm_sq_eq_sum]
    have hcomp := laplacian_add_compl_quad G x.ofLp
    have hnn := laplacian_quad_nonneg Gᶜ x.ofLp
    have hsq : 0 ≤ (∑ j : Fin n, x.ofLp j) ^ 2 := sq_nonneg _
    change dotProduct x.ofLp (laplacianMatrix G *ᵥ x.ofLp) ≤ (n : ℝ) * ∑ j : Fin n, x.ofLp j ^ 2
    linarith

private lemma lapEigAsc_zero_and_mono (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    lapEigAsc G ⟨0, by omega⟩ = 0 ∧ Monotone (lapEigAsc G) := by
  have hmono : Monotone (lapEigAsc G) := by
    intro i j hij
    unfold lapEigAsc
    exact (laplacian_isHermitian G).eigenvalues₀_antitone (by
      show n - 1 - j.1 ≤ n - 1 - i.1
      have : i.1 ≤ j.1 := hij
      omega)
  have hge : 0 ≤ lapEigAsc G ⟨0, by omega⟩ := lapEigAsc_nonneg G ⟨0, by omega⟩
  have hle : lapEigAsc G ⟨0, by omega⟩ ≤ 0 := by
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
    have hones_ne : ones ≠ 0 := by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, by omega⟩) h
      simp [ones] at this
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {ones}
    have hdimS : Module.finrank ℝ S = 1 := finrank_span_singleton hones_ne
    unfold lapEigAsc
    refine hermitian_rayleigh_bounds_upper (laplacian_isHermitian G)
      ⟨n - 1 - 0, by simp [Fintype.card_fin]; omega⟩ 0 S (by dsimp; omega) ?_
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [zero_mul, quad_eq_inner]
    have hmul : laplacianMatrix G *ᵥ (c • ones).ofLp = 0 := by
      change laplacianMatrix G *ᵥ (c • (fun _ : Fin n => (1 : ℝ))) = 0
      rw [Matrix.mulVec_smul, laplacian_mulVec_ones, smul_zero]
    rw [hmul, dotProduct_zero]
  exact ⟨le_antisymm hle hge, hmono⟩

private lemma lapEigAsc_compl_duality (n : ℕ) (G : SimpleGraph (Fin n)) (i : Fin n)
    (hi : 1 ≤ i.1) :
    lapEigAsc G i + lapEigAsc Gᶜ ⟨n - i.1, by omega⟩ = (n : ℝ) := by
  let hA := laplacian_isHermitian G
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, by omega⟩) h
    simp [ones] at this
  let L1 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {ones}
  have hdimL1 : Module.finrank ℝ L1 = 1 := finrank_span_singleton hones_ne
  let L1p : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := L1ᗮ
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  have hdimL1p : Module.finrank ℝ L1p = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal L1
    change Module.finrank ℝ L1 + Module.finrank ℝ L1p =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at hadd
    rw [hdimL1, hdimE] at hadd
    omega
  have hsum_zero_of_orth : ∀ x ∈ L1p, ∑ j : Fin n, x.ofLp j = 0 := by
    intro x hx
    have hinner : inner ℝ ones x = 0 := hx ones (Submodule.subset_span (Set.mem_singleton _))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [ones, dotProduct] using hinner
  have hquad_compl_orth : ∀ x ∈ L1p,
      inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix Gᶜ) x) =
        (n : ℝ) * ‖x‖ ^ 2 - inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix G) x) := by
    intro x hx
    rw [quad_eq_inner, quad_eq_inner, norm_sq_eq_sum]
    have hcomp := laplacian_add_compl_quad G x.ofLp
    have hs := hsum_zero_of_orth x hx
    rw [hs] at hcomp
    change dotProduct x.ofLp (laplacianMatrix Gᶜ *ᵥ x.ofLp) =
      (n : ℝ) * ∑ j : Fin n, x.ofLp j ^ 2 - dotProduct x.ofLp (laplacianMatrix G *ᵥ x.ofLp)
    linarith
  have hray_expand : ∀ (p : Fin (Fintype.card (Fin n)) → Prop) (x : EuclideanSpace ℝ (Fin n)),
      (∀ j, ¬ p j → inner ℝ (b j) x = 0) →
      ‖x‖ ^ 2 = ∑ j, (inner ℝ (b j) x) ^ 2 ∧
      inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix G) x) =
        ∑ j, hA.eigenvalues₀ j * (inner ℝ (b j) x) ^ 2 := by
    intro p x _
    refine ⟨?_, ?_⟩
    · have := b.sum_sq_norm_inner_right x
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    · have hTx : Matrix.toEuclideanLin (laplacianMatrix G) x =
          ∑ j, (hA.eigenvalues₀ j * inner ℝ (b j) x) • b j := by
        conv_lhs => rw [← b.sum_repr' x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        have hev : Matrix.toEuclideanLin (laplacianMatrix G) (b j) =
            hA.eigenvalues₀ j • b j := by
          simpa [Matrix.IsHermitian.eigenvalues₀, b] using
            hT.apply_eigenvectorBasis finrank_euclideanSpace j
        rw [hev, smul_smul, mul_comm]
      rw [hTx, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, real_inner_comm x (b j)]
      ring
  let kG : Fin (Fintype.card (Fin n)) := ⟨n - 1 - i.1, by simp [Fintype.card_fin]; omega⟩
  let kGc : Fin (Fintype.card (Fin n)) := ⟨n - 1 - (n - i.1), by simp [Fintype.card_fin]; omega⟩
  have hkGc_val : kGc.1 = i.1 - 1 := by dsimp [kGc]; omega
  -- Part A: n - lapEigAsc G i ≤ lapEigAsc Gᶜ ⟨n - i, _⟩
  have hge : (n : ℝ) - lapEigAsc G i ≤ lapEigAsc Gᶜ ⟨n - i.1, by omega⟩ := by
    let idx : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun j => kG ≤ j)
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b '' (idx : Set _))
    have hcard_idx : idx.card = i.1 + 1 := by
      have : idx = Finset.Ici kG := by ext j; simp [idx]
      rw [this, Fin.card_Ici]
      dsimp [kG]
      simp [Fintype.card_fin]
      omega
    have hdimT : Module.finrank ℝ T = i.1 + 1 := by
      have hli : LinearIndependent ℝ (fun j : idx => b j.1) :=
        b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      have himg : b '' (idx : Set _) = Set.range (fun j : idx => b j.1) := by ext x; simp
      rw [show T = Submodule.span ℝ (Set.range (fun j : idx => b j.1)) by simp [T, himg]]
      rw [finrank_span_eq_card hli, Fintype.card_coe, hcard_idx]
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := T ⊓ L1p
    have hdimS : kGc.1 + 1 ≤ Module.finrank ℝ S := by
      have hsup_le : Module.finrank ℝ (T ⊔ L1p : Submodule ℝ _) ≤ n := by
        have := Submodule.finrank_le (T ⊔ L1p); omega
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq T L1p
      change Module.finrank ℝ (T ⊔ L1p : Submodule ℝ _) + Module.finrank ℝ S =
        Module.finrank ℝ T + Module.finrank ℝ L1p at hadd
      rw [hdimT, hdimL1p] at hadd
      have hi_lt : i.1 < n := i.2
      dsimp [kGc]
      omega
    unfold lapEigAsc
    refine hermitian_rayleigh_bounds_lower (laplacian_isHermitian Gᶜ) kGc
      ((n : ℝ) - hA.eigenvalues₀ kG) S hdimS ?_
    intro x hx
    rcases hx with ⟨hxT, hxL⟩
    rw [hquad_compl_orth x hxL]
    have hcz : ∀ j, ¬ (kG ≤ j) → inner ℝ (b j) x = 0 := by
      intro j hj
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hxT
      · rintro y ⟨r, hr, rfl⟩
        exact b.orthonormal.2 (fun h => hj (h ▸ (by simpa [idx] using hr : kG ≤ r)))
      · simp
      · intro u v _ _ hu hv; simp [inner_add_right, hu, hv]
      · intro r u _ hu; simp [inner_smul_right, hu]
    obtain ⟨hnorm, hray⟩ := hray_expand (fun j => kG ≤ j) x hcz
    have hG_le : inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix G) x) ≤
        hA.eigenvalues₀ kG * ‖x‖ ^ 2 := by
      rw [hnorm, hray, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : kG ≤ j
      · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hj) (sq_nonneg _)
      · simp [hcz j hj]
    linarith
  -- Part B: lapEigAsc Gᶜ ⟨n - i, _⟩ ≤ n - lapEigAsc G i
  have hle : lapEigAsc Gᶜ ⟨n - i.1, by omega⟩ ≤ (n : ℝ) - lapEigAsc G i := by
    by_cases h0 : hA.eigenvalues₀ kG = 0
    · have : lapEigAsc G i = 0 := h0
      rw [this, sub_zero]
      exact lapEigAsc_le_n Gᶜ ⟨n - i.1, by omega⟩
    · have hpos_eig : 0 < hA.eigenvalues₀ kG :=
        lt_of_le_of_ne (lapEigAsc_nonneg G i) (Ne.symm h0)
      let idx : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun j => j ≤ kG)
      let T : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b '' (idx : Set _))
      have hcard_idx : idx.card = n - i.1 := by
        have : idx = Finset.Iic kG := by ext j; simp [idx]
        rw [this, Fin.card_Iic]
        dsimp [kG]
        omega
      have hdimT : Module.finrank ℝ T = n - i.1 := by
        have hli : LinearIndependent ℝ (fun j : idx => b j.1) :=
          b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
        have himg : b '' (idx : Set _) = Set.range (fun j : idx => b j.1) := by ext x; simp
        rw [show T = Submodule.span ℝ (Set.range (fun j : idx => b j.1)) by simp [T, himg]]
        rw [finrank_span_eq_card hli, Fintype.card_coe, hcard_idx]
      have hT_sub_L1p : T ≤ L1p := by
        refine Submodule.span_le.mpr ?_
        rintro y ⟨j, hj, rfl⟩
        have hj_le : j ≤ kG := by simpa [idx] using hj
        have hpos_j : 0 < hA.eigenvalues₀ j :=
          lt_of_lt_of_le hpos_eig (hA.eigenvalues₀_antitone hj_le)
        intro z hz
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        have hev : Matrix.toEuclideanLin (laplacianMatrix G) (b j) =
            hA.eigenvalues₀ j • b j := by
          simpa [Matrix.IsHermitian.eigenvalues₀, b] using
            hT.apply_eigenvectorBasis finrank_euclideanSpace j
        have hL1 : Matrix.toEuclideanLin (laplacianMatrix G) ones = 0 := by
          ext v
          simpa [ones, Matrix.toEuclideanLin_apply] using
            congrFun (laplacian_mulVec_ones G) v
        have hsym := hT (b j) ones
        rw [hev, hL1, inner_smul_left, inner_zero_right] at hsym
        have hbj1 : inner ℝ (b j) ones = 0 := by
          simp only [RCLike.conj_to_real] at hsym
          exact (mul_eq_zero.mp hsym).resolve_left hpos_j.ne'
        rw [inner_smul_left, real_inner_comm (b j) ones, hbj1, mul_zero]
      have hdisj : T ⊓ L1 = ⊥ := by
        refine eq_bot_iff.mpr fun x ⟨hxT, hxL1⟩ => ?_
        have horth : inner ℝ x x = 0 := hT_sub_L1p hxT x hxL1
        exact inner_self_eq_zero.mp horth
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := T ⊔ L1
      have hdimS : n - kGc.1 ≤ Module.finrank ℝ S := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq T L1
        change Module.finrank ℝ S + Module.finrank ℝ (T ⊓ L1 : Submodule ℝ _) =
          Module.finrank ℝ T + Module.finrank ℝ L1 at hadd
        rw [hdisj, finrank_bot, add_zero, hdimT, hdimL1] at hadd
        have hi_lt : i.1 < n := i.2
        dsimp [kGc]
        omega
      have hne_le : (n : ℝ) - hA.eigenvalues₀ kG ≥ 0 := by
        have := lapEigAsc_le_n G i
        change hA.eigenvalues₀ kG ≤ (n : ℝ) at this
        linarith
      unfold lapEigAsc
      refine hermitian_rayleigh_bounds_upper (laplacian_isHermitian Gᶜ) kGc
        ((n : ℝ) - hA.eigenvalues₀ kG) S hdimS ?_
      intro x hx
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨y, hyT, z, hzL1, rfl⟩
      have hy_orth : y ∈ L1p := hT_sub_L1p hyT
      have hLz : Matrix.toEuclideanLin (laplacianMatrix Gᶜ) z = 0 := by
        rw [Submodule.mem_span_singleton] at hzL1
        rcases hzL1 with ⟨c, rfl⟩
        rw [map_smul]
        have : Matrix.toEuclideanLin (laplacianMatrix Gᶜ) ones = 0 := by
          ext v
          simpa [ones, Matrix.toEuclideanLin_apply] using
            congrFun (laplacian_mulVec_ones Gᶜ) v
        rw [this, smul_zero]
      have hsym_c := Matrix.isSymmetric_toEuclideanLin_iff.mpr (laplacian_isHermitian Gᶜ)
      have hray_y :
          inner ℝ (y + z) (Matrix.toEuclideanLin (laplacianMatrix Gᶜ) (y + z)) =
            inner ℝ y (Matrix.toEuclideanLin (laplacianMatrix Gᶜ) y) := by
        rw [map_add, hLz, add_zero, inner_add_left, ← hsym_c z y, hLz, inner_zero_left, add_zero]
      have hnorm_add : ‖y‖ ^ 2 ≤ ‖y + z‖ ^ 2 := by
        have hyz : inner ℝ y z = 0 := by
          rw [real_inner_comm]
          exact hy_orth z hzL1
        rw [norm_add_sq_real, hyz, mul_zero, add_zero]
        linarith [sq_nonneg ‖z‖]
      rw [hray_y, hquad_compl_orth y hy_orth]
      have hcz : ∀ j, ¬ (j ≤ kG) → inner ℝ (b j) y = 0 := by
        intro j hj
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hyT
        · rintro w ⟨r, hr, rfl⟩
          exact b.orthonormal.2 (fun h => hj (h ▸ (by simpa [idx] using hr : r ≤ kG)))
        · simp
        · intro u v _ _ hu hv; simp [inner_add_right, hu, hv]
        · intro r u _ hu; simp [inner_smul_right, hu]
      obtain ⟨hnorm, hray⟩ := hray_expand (fun j => j ≤ kG) y hcz
      have hG_ge : hA.eigenvalues₀ kG * ‖y‖ ^ 2 ≤
          inner ℝ y (Matrix.toEuclideanLin (laplacianMatrix G) y) := by
        rw [hnorm, hray, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j ≤ kG
        · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hj) (sq_nonneg _)
        · simp [hcz j hj]
      nlinarith
  linarith

private lemma lapEigAsc_mono_graph (n : ℕ) (G G' : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hGG : G ≤ G') :
    lapEigAsc G ⟨1, by omega⟩ ≤ lapEigAsc G' ⟨1, by omega⟩ := by
  let hA' := laplacian_isHermitian G'
  let hT' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA'
  let b' := hT'.eigenvectorBasis finrank_euclideanSpace
  let k : Fin (Fintype.card (Fin n)) := ⟨n - 1 - 1, by simp [Fintype.card_fin]; omega⟩
  let idx : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun j => k ≤ j)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b' '' (idx : Set _))
  have hcard_idx : idx.card = 2 := by
    have : idx = Finset.Ici k := by ext j; simp [idx]
    rw [this, Fin.card_Ici]
    dsimp [k]
    simp [Fintype.card_fin]
    omega
  have hdimS : n - k.1 ≤ Module.finrank ℝ S := by
    have hli : LinearIndependent ℝ (fun j : idx => b' j.1) :=
      b'.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    have himg : b' '' (idx : Set _) = Set.range (fun j : idx => b' j.1) := by ext x; simp
    rw [show S = Submodule.span ℝ (Set.range (fun j : idx => b' j.1)) by simp [S, himg]]
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard_idx]
    dsimp [k]; omega
  unfold lapEigAsc
  refine hermitian_rayleigh_bounds_upper (laplacian_isHermitian G) k (hA'.eigenvalues₀ k) S
    hdimS ?_
  intro x hx
  have hmono : inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix G) x) ≤
      inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix G') x) := by
    rw [quad_eq_inner, quad_eq_inner]
    exact laplacian_quad_mono hGG x.ofLp
  have hcz : ∀ j, ¬ (k ≤ j) → inner ℝ (b' j) x = 0 := by
    intro j hj
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨r, hr, rfl⟩
      exact b'.orthonormal.2 (fun h => hj (h ▸ (by simpa [idx] using hr : k ≤ r)))
    · simp
    · intro u v _ _ hu hv; simp [inner_add_right, hu, hv]
    · intro r u _ hu; simp [inner_smul_right, hu]
  have hnorm : ‖x‖ ^ 2 = ∑ j, (inner ℝ (b' j) x) ^ 2 := by
    have := b'.sum_sq_norm_inner_right x
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hTx : Matrix.toEuclideanLin (laplacianMatrix G') x =
      ∑ j, (hA'.eigenvalues₀ j * inner ℝ (b' j) x) • b' j := by
    conv_lhs => rw [← b'.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hev : Matrix.toEuclideanLin (laplacianMatrix G') (b' j) =
        hA'.eigenvalues₀ j • b' j := by
      simpa [Matrix.IsHermitian.eigenvalues₀, b'] using
        hT'.apply_eigenvectorBasis finrank_euclideanSpace j
    rw [hev, smul_smul, mul_comm]
  have hray : inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix G') x) =
      ∑ j, hA'.eigenvalues₀ j * (inner ℝ (b' j) x) ^ 2 := by
    rw [hTx, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm x (b' j)]
    ring
  have hup : inner ℝ x (Matrix.toEuclideanLin (laplacianMatrix G') x) ≤
      hA'.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [hnorm, hray, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : k ≤ j
    · exact mul_le_mul_of_nonneg_right (hA'.eigenvalues₀_antitone hj) (sq_nonneg _)
    · simp [hcz j hj]
  exact hmono.trans hup

/-! ### Section 4: Lemma 3.4 (`lem:twins`) -/

private lemma lem_twins (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : ℕ)
    (hdeg : ∀ u ∈ S, (Finset.univ.filter (G.Adj u)).card = d)
    (htwin : ∀ u ∈ S, ∀ v ∈ S, ∀ w : Fin n, G.Adj u w ↔ G.Adj v w) :
    S.card - 1 ≤ Module.finrank ℝ
      (LinearMap.ker (Matrix.toLin' (laplacianMatrix G - (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))) := by
  by_cases hcard : S.card ≤ 1
  · omega
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0⟩ := hne
  let T : Finset (Fin n) := S.erase u0
  let v : T → (Fin n → ℝ) := fun u => Pi.single u.1 (1 : ℝ) - Pi.single u0 (1 : ℝ)
  have hindep_S : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w := by
    intro u hu w hw hadj
    exact G.loopless.irrefl w ((htwin u hu w hw w).mp hadj)
  have hmem_ker : ∀ u : T,
      v u ∈ LinearMap.ker (Matrix.toLin'
        (laplacianMatrix G - (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    intro u
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    have huS : u.1 ∈ S := Finset.mem_of_mem_erase u.2
    have hune : u.1 ≠ u0 := Finset.ne_of_mem_erase u.2
    ext w
    rw [laplacian_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwu : w = u.1
    · subst hwu
      have hsum0 : ∑ z ∈ Finset.univ.filter (G.Adj u.1), v u z = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hadj : G.Adj u.1 z := (Finset.mem_filter.mp hz).2
        have hzu : z ≠ u.1 := hadj.ne'
        have hzu0 : z ≠ u0 := fun h => hindep_S u.1 huS u0 hu0 (h ▸ hadj)
        simp [v, Pi.single_eq_of_ne hzu, Pi.single_eq_of_ne hzu0]
      rw [hdeg u.1 huS, hsum0, sub_zero]
    · by_cases hwu0 : w = u0
      · rw [hwu0]
        have hsum0 : ∑ z ∈ Finset.univ.filter (G.Adj u0), v u z = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have hadj : G.Adj u0 z := (Finset.mem_filter.mp hz).2
          have hzu0 : z ≠ u0 := hadj.ne'
          have hzu : z ≠ u.1 := fun h => hindep_S u0 hu0 u.1 huS (h ▸ hadj)
          simp [v, Pi.single_eq_of_ne hzu, Pi.single_eq_of_ne hzu0]
        rw [hdeg u0 hu0, hsum0, sub_zero]
      · have hvw : v u w = 0 := by
          simp [v, Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwu0]
        rw [hvw, mul_zero, mul_zero, zero_sub, neg_eq_zero]
        simp only [v, Pi.sub_apply]
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ z ∈ Finset.univ.filter (G.Adj w), Pi.single u.1 (1 : ℝ) z =
            if G.Adj w u.1 then 1 else 0 := by
          rw [Finset.sum_filter]
          rw [Finset.sum_eq_single u.1]
          · simp
          · intro z _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ z ∈ Finset.univ.filter (G.Adj w), Pi.single u0 (1 : ℝ) z =
            if G.Adj w u0 then 1 else 0 := by
          rw [Finset.sum_filter]
          rw [Finset.sum_eq_single u0]
          · simp
          · intro z _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]
        have hiff : G.Adj w u.1 ↔ G.Adj w u0 := by
          rw [G.adj_comm w u.1, G.adj_comm w u0]
          exact htwin u.1 huS u0 hu0 w
        exact sub_eq_zero.mpr (if_congr hiff rfl rfl)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hev := congrFun hc u.1
    rw [Finset.sum_apply, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single u] at hev
    · have hune : u.1 ≠ u0 := Finset.ne_of_mem_erase u.2
      simpa [v, Pi.single_eq_of_ne hune] using hev
    · intro w _ hwu
      have hne1 : u.1 ≠ w.1 := fun h => hwu (Subtype.ext h.symm)
      have hne2 : u.1 ≠ u0 := Finset.ne_of_mem_erase u.2
      simp [v, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · intro h; exact absurd (Finset.mem_univ u) h
  let sub : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  have hsub_le : sub ≤ LinearMap.ker (Matrix.toLin'
      (laplacianMatrix G - (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
    Submodule.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact hmem_ker u)
  have hfin : Module.finrank ℝ sub = T.card := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hTcard : T.card = S.card - 1 := Finset.card_erase_of_mem hu0
  calc S.card - 1 = Module.finrank ℝ sub := by rw [hfin, hTcard]
    _ ≤ _ := Submodule.finrank_mono hsub_le

/-! ### Section 5: Das no-dominating-edge bound and Propositions 3.1–3.2 -/

private lemma das_no_dom_edge (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    (hnd : HasNoDominatingEdge G) :
    lapEigAsc G ⟨n - 1, by omega⟩ ≤ (n : ℝ) - 1 := by
  let hA := laplacian_isHermitian G
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  have hlam_eq : lapEigAsc G ⟨n - 1, by omega⟩ = hA.eigenvalues₀ k0 := by
    unfold lapEigAsc; apply congrArg hA.eigenvalues₀; exact Fin.ext (by dsimp [k0]; omega)
  rw [hlam_eq]
  set lam := hA.eigenvalues₀ k0
  by_cases h0 : lam = 0
  · rw [h0]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlam_pos : 0 < lam := by
    have hnn : 0 ≤ lam := by rw [← hlam_eq]; exact lapEigAsc_nonneg G ⟨n - 1, by omega⟩
    exact lt_of_le_of_ne hnn (Ne.symm h0)
  let x : EuclideanSpace ℝ (Fin n) := b k0
  have hx_ne : x ≠ 0 := b.orthonormal.ne_zero k0
  have hLx : ∀ w : Fin n, (laplacianMatrix G *ᵥ x.ofLp) w = lam * x.ofLp w := by
    have hev : Matrix.toEuclideanLin (laplacianMatrix G) x = lam • x := by
      simpa [Matrix.IsHermitian.eigenvalues₀, b, x, lam] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace k0
    intro w
    simpa [Matrix.toEuclideanLin_apply] using congrFun (congrArg WithLp.ofLp hev) w
  have hsum_zero : ∑ w : Fin n, x.ofLp w = 0 := by
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
    have hL1 : Matrix.toEuclideanLin (laplacianMatrix G) ones = 0 := by
      ext w
      simpa [ones, Matrix.toEuclideanLin_apply] using congrFun (laplacian_mulVec_ones G) w
    have hsym := hT x ones
    have hev : Matrix.toEuclideanLin (laplacianMatrix G) x = lam • x := by
      simpa [Matrix.IsHermitian.eigenvalues₀, b, x, lam] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace k0
    rw [hev, hL1, inner_smul_left, inner_zero_right] at hsym
    simp only [RCLike.conj_to_real] at hsym
    have hx1 : inner ℝ x ones = 0 := (mul_eq_zero.mp hsym).resolve_left hlam_pos.ne'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hx1
    simpa [ones, dotProduct] using hx1
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ x.ofLp huniv
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ x.ofLp huniv
  have hdiff_pos : 0 < x.ofLp u - x.ofLp v := by
    by_contra h
    have heq : x.ofLp u = x.ofLp v := le_antisymm (by linarith) (hv_min u (Finset.mem_univ u))
    have hconst : ∀ w : Fin n, x.ofLp w = x.ofLp u := fun w =>
      le_antisymm (hu_max w (Finset.mem_univ w)) (heq ▸ hv_min w (Finset.mem_univ w))
    have : (n : ℝ) * x.ofLp u = 0 := by
      rw [← hsum_zero]
      simp [hconst]
    have hxu : x.ofLp u = 0 := (mul_eq_zero.mp this).resolve_left (by positivity)
    apply hx_ne
    ext w
    rw [show x w = x.ofLp w from rfl, hconst w, hxu]
    rfl
  let Nu : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  let Nv : Finset (Fin n) := Finset.univ.filter (G.Adj v)
  have hLu_eq : (laplacianMatrix G *ᵥ x.ofLp) u = ∑ w ∈ Nu, (x.ofLp u - x.ofLp w) := by
    rw [laplacian_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hLv_eq : -(laplacianMatrix G *ᵥ x.ofLp) v = ∑ w ∈ Nv, (x.ofLp w - x.ofLp v) := by
    rw [laplacian_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsplit :
      (∑ w ∈ Nu, (x.ofLp u - x.ofLp w)) + (∑ w ∈ Nv, (x.ofLp w - x.ofLp v)) =
      ∑ w ∈ Nu ∪ Nv,
        ((if w ∈ Nu then x.ofLp u - x.ofLp w else 0) +
         (if w ∈ Nv then x.ofLp w - x.ofLp v else 0)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
  have hterm_le : ∀ w : Fin n,
      (if w ∈ Nu then x.ofLp u - x.ofLp w else 0) +
      (if w ∈ Nv then x.ofLp w - x.ofLp v else 0) ≤ x.ofLp u - x.ofLp v := by
    intro w
    have h1 : 0 ≤ x.ofLp u - x.ofLp w := sub_nonneg.mpr (hu_max w (Finset.mem_univ w))
    have h2 : 0 ≤ x.ofLp w - x.ofLp v := sub_nonneg.mpr (hv_min w (Finset.mem_univ w))
    split_ifs <;> linarith
  have hcard_le : (Nu ∪ Nv).card ≤ n - 1 := by
    by_cases huv : G.Adj u v
    · obtain ⟨w, hwu, hwv, hnuw, hnvw⟩ := hnd u v huv
      have hw_not : w ∉ Nu ∪ Nv := by
        simp [Nu, Nv, hnuw, hnvw]
      have hss : (Nu ∪ Nv) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h => hw_not (h ▸ Finset.mem_univ w)
      have hlt : (Nu ∪ Nv).card < n := by
        simpa [Finset.card_fin] using Finset.card_lt_card hss
      omega
    · have hu_not : u ∉ Nu ∪ Nv := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Nu, Nv, not_or]
        exact ⟨G.loopless.irrefl u, fun h => huv h.symm⟩
      have hss : (Nu ∪ Nv) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h => hu_not (h ▸ Finset.mem_univ u)
      have hlt : (Nu ∪ Nv).card < n := by
        simpa [Finset.card_fin] using Finset.card_lt_card hss
      omega
  have hmain_le : lam * (x.ofLp u - x.ofLp v) ≤ ((n : ℝ) - 1) * (x.ofLp u - x.ofLp v) := by
    calc lam * (x.ofLp u - x.ofLp v)
        = (laplacianMatrix G *ᵥ x.ofLp) u + -(laplacianMatrix G *ᵥ x.ofLp) v := by
          rw [hLx u, hLx v]; ring
      _ = (∑ w ∈ Nu, (x.ofLp u - x.ofLp w)) + (∑ w ∈ Nv, (x.ofLp w - x.ofLp v)) := by
          rw [hLu_eq, hLv_eq]
      _ = ∑ w ∈ Nu ∪ Nv,
            ((if w ∈ Nu then x.ofLp u - x.ofLp w else 0) +
             (if w ∈ Nv then x.ofLp w - x.ofLp v else 0)) := hsplit
      _ ≤ ∑ _w ∈ Nu ∪ Nv, (x.ofLp u - x.ofLp v) := Finset.sum_le_sum fun w _ => hterm_le w
      _ = ((Nu ∪ Nv).card : ℝ) * (x.ofLp u - x.ofLp v) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) - 1) * (x.ofLp u - x.ofLp v) := by
          apply mul_le_mul_of_nonneg_right _ hdiff_pos.le
          have h1 : ((Nu ∪ Nv).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          rwa [Nat.cast_sub hn, Nat.cast_one] at h1
  nlinarith

private lemma diam_le_two_bounds (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hdiam : ∀ u v : Fin n, G.edist u v ≤ 2) :
    1 ≤ lapEigAsc G ⟨1, by omega⟩ ∧
    fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩ := by
  have hnd : HasNoDominatingEdge Gᶜ := by
    intro u v huv
    have hne : u ≠ v := huv.1
    have hnot : ¬ G.Adj u v := huv.2
    have hge2 : 2 ≤ G.edist u v := by
      by_contra hlt
      push_neg at hlt
      have hle1 : G.edist u v ≤ 1 := by
        cases hd : G.edist u v with
        | top => simp [hd] at hlt
        | coe m =>
          rw [hd] at hlt
          have : m < 2 := by exact_mod_cast hlt
          have : m ≤ 1 := by omega
          exact_mod_cast this
      rcases G.edist_le_one_iff_adj_or_eq.mp hle1 with h | h
      · exact hnot h
      · exact hne h
    have heq2 : G.edist u v = 2 := le_antisymm (hdiam u v) hge2
    obtain ⟨w, huw, hvw⟩ := (G.edist_eq_two_iff.mp heq2).2.2
    exact ⟨w, huw.ne', hvw.ne', fun hc => hc.2 huw, fun hc => hc.2 hvw⟩
  have hmax_le : lapEigAsc Gᶜ ⟨n - 1, by omega⟩ ≤ (n : ℝ) - 1 :=
    das_no_dom_edge n Gᶜ (by omega) hnd
  have hdual := lapEigAsc_compl_duality n G ⟨1, by omega⟩ le_rfl
  have h1 : 1 ≤ lapEigAsc G ⟨1, by omega⟩ := by linarith
  have hempty : farSet G = ∅ := by
    ext v
    simp only [farSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro x hx
    exact not_lt_of_ge (hdiam x v) (lt_of_lt_of_le (by norm_num) hx)
  have hf : fBound n ((farSet G).ncard / 2 : ℝ) = 1 := by
    rw [hempty, Set.ncard_empty]
    simp only [Nat.cast_zero, zero_div]
    exact fBound_zero (by exact_mod_cast (by omega : 1 ≤ n))
  exact ⟨h1, hf ▸ h1⟩

private lemma diam_ge_four_compl (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hdiam : ∃ u v : Fin n, 4 ≤ G.edist u v) :
    1 ≤ lapEigAsc Gᶜ ⟨1, by omega⟩ := by
  obtain ⟨u, v, huv⟩ := hdiam
  have hnd : HasNoDominatingEdge G := by
    intro a b hab
    by_contra h
    push_neg at h
    have hdom : ∀ w : Fin n, G.edist a w ≤ 1 ∨ G.edist b w ≤ 1 := by
      intro w
      by_cases hwa : w = a
      · left; subst hwa; simp
      · by_cases hwb : w = b
        · right; subst hwb; simp
        · by_cases haw : G.Adj a w
          · left; exact (G.edist_eq_one_iff_adj.mpr haw).le
          · right; exact (G.edist_eq_one_iff_adj.mpr (h w hwa hwb haw)).le
    have hab1 : G.edist a b = 1 := G.edist_eq_one_iff_adj.mpr hab
    have hle3 : G.edist u v ≤ 3 := by
      rcases hdom u with hu | hu <;> rcases hdom v with hv | hv
      · calc G.edist u v ≤ G.edist u a + G.edist a v := G.edist_triangle
          _ = G.edist a u + G.edist a v := by rw [G.edist_comm (u := u) (v := a)]
          _ ≤ 1 + 1 := add_le_add hu hv
          _ ≤ 3 := by norm_num
      · calc G.edist u v ≤ G.edist u a + G.edist a v := G.edist_triangle
          _ ≤ G.edist u a + (G.edist a b + G.edist b v) := add_le_add_right G.edist_triangle _
          _ = G.edist a u + (1 + G.edist b v) := by rw [G.edist_comm (u := u) (v := a), hab1]
          _ ≤ 1 + (1 + 1) := add_le_add hu (add_le_add_right hv 1)
          _ = 3 := by norm_num
      · calc G.edist u v ≤ G.edist u b + G.edist b v := G.edist_triangle
          _ ≤ G.edist u b + (G.edist b a + G.edist a v) := add_le_add_right G.edist_triangle _
          _ = G.edist b u + (1 + G.edist a v) := by
            rw [G.edist_comm (u := u) (v := b), G.edist_comm (u := b) (v := a), hab1]
          _ ≤ 1 + (1 + 1) := add_le_add hu (add_le_add_right hv 1)
          _ = 3 := by norm_num
      · calc G.edist u v ≤ G.edist u b + G.edist b v := G.edist_triangle
          _ = G.edist b u + G.edist b v := by rw [G.edist_comm (u := u) (v := b)]
          _ ≤ 1 + 1 := add_le_add hu hv
          _ ≤ 3 := by norm_num
    exact not_lt_of_ge hle3 (lt_of_lt_of_le (by norm_num) huv)
  have hmax_le : lapEigAsc G ⟨n - 1, by omega⟩ ≤ (n : ℝ) - 1 :=
    das_no_dom_edge n G (by omega) hnd
  have hdual := lapEigAsc_compl_duality n Gᶜ ⟨1, by omega⟩ le_rfl
  rw [compl_compl] at hdual
  linarith

private lemma diam_ge_five_bounds (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hdiam : ∃ u v : Fin n, 5 ≤ G.edist u v) :
    farSet G = Set.univ ∧
    fBound n ((farSet G).ncard / 2 : ℝ) ≤ lapEigAsc G ⟨1, by omega⟩ := by
  obtain ⟨u, v, huv⟩ := hdiam
  have huniv : farSet G = Set.univ := by
    ext w
    simp only [farSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_contra h
    push_neg at h
    have hu : G.edist u w < 3 := h u
    have hv : G.edist v w < 3 := h v
    have hle2 : ∀ a b : Fin n, G.edist a b < 3 → G.edist a b ≤ 2 := by
      intro a b hab
      cases hd : G.edist a b with
      | top => simp [hd] at hab
      | coe m =>
        rw [hd] at hab
        have : m < 3 := by exact_mod_cast hab
        have : m ≤ 2 := by omega
        exact_mod_cast this
    have hle4 : G.edist u v ≤ 4 := by
      calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
        _ = G.edist u w + G.edist v w := by rw [G.edist_comm (u := w) (v := v)]
        _ ≤ 2 + 2 := add_le_add (hle2 u w hu) (hle2 v w hv)
        _ = 4 := by norm_num
    exact not_lt_of_ge hle4 (lt_of_lt_of_le (by norm_num) huv)
  have hncard : (farSet G).ncard = n := by
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hf0 : fBound n ((farSet G).ncard / 2 : ℝ) = 0 := by
    rw [hncard]
    exact fBound_half (by positivity)
  exact ⟨huniv, hf0 ▸ lapEigAsc_nonneg G ⟨1, by omega⟩⟩

/-! ### Section 6: Lemma 4.3 (`lem:4equations`) -/

private lemma lem_4equations (n : ℝ) (hn : 5 ≤ n) :
    dandPoly n (2 - goldenRatio) = -1 ∧
    0 < dandPoly n (2 - goldenRatio + 1 / n) ∧
    dandPoly n (n - 1) = -1 ∧
    0 < dandPoly n (n - 1 + 1 / n) ∧
    (∃ r ∈ Set.Ioo (2 - goldenRatio) (2 - goldenRatio + 1 / n), dandPoly n r = 0) ∧
    (∃ r ∈ Set.Ioo (n - 1) (n - 1 + 1 / n), dandPoly n r = 0) := by
  have hn_pos : 0 < n := by linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
    unfold goldenRatio; nlinarith [hsq5]
  have h1 : dandPoly n (2 - goldenRatio) = -1 := by
    unfold dandPoly
    have h1' : (2 - goldenRatio) ^ 2 = 5 - 3 * goldenRatio := by nlinarith [hphi_sq]
    have h2' : (2 - goldenRatio) ^ 3 = 13 - 8 * goldenRatio := by nlinarith [hphi_sq, h1']
    nlinarith [h1', h2']
  have h2 : 0 < dandPoly n (2 - goldenRatio + 1 / n) := by
    set t := 2 - goldenRatio
    have hinv_pos : 0 < 1 / n := by positivity
    have hinv_le : 1 / n ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hn
    have hinv_sq_le : (1 / n) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
    have hsq5_gt : (2.2 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, hsq5]
    have hphi_eq : 2 * goldenRatio = 1 + Real.sqrt 5 := by unfold goldenRatio; ring
    have hexp : dandPoly n (t + 1 / n) =
        (Real.sqrt 5 - 1) + (4 - 5 * goldenRatio) * (1 / n) +
        (4 - 3 * goldenRatio) * (1 / n) ^ 2 + (1 / n) ^ 3 := by
      unfold dandPoly
      have hn_inv : n * (1 / n) = 1 := by field_simp
      have ht2 : t ^ 2 = 5 - 3 * goldenRatio := by dsimp [t]; nlinarith [hphi_sq]
      have ht3 : t ^ 3 = 13 - 8 * goldenRatio := by dsimp [t]; nlinarith [hphi_sq, ht2]
      have hterm1 : t ^ 3 - (n + 2) * t ^ 2 + (3 * n - 2) * t - n = -1 := by
        nlinarith [ht2, ht3]
      have hterm2 : (3 * t ^ 2 - 2 * (n + 2) * t + (3 * n - 2)) * (1 / n) =
          Real.sqrt 5 + (4 - 5 * goldenRatio) * (1 / n) + 1 * (1 / n) := by
        have hstep : 3 * t ^ 2 - 2 * (n + 2) * t + (3 * n - 2) =
            n * Real.sqrt 5 + (5 - 5 * goldenRatio) := by
          dsimp [t] at ht2 ⊢
          nlinarith [ht2, hphi_eq]
        rw [hstep]
        field_simp
        ring
      have hterm3 : (3 * t - (n + 2)) * (1 / n) ^ 2 =
          -(1 / n) + (4 - 3 * goldenRatio) * (1 / n) ^ 2 := by
        dsimp [t]
        have : n * (1 / n) ^ 2 = 1 / n := by
          rw [sq, ← mul_assoc, hn_inv, one_mul]
        linarith
      calc (t + 1 / n) ^ 3 - (n + 2) * (t + 1 / n) ^ 2 + (3 * n - 2) * (t + 1 / n) - n
          = (t ^ 3 - (n + 2) * t ^ 2 + (3 * n - 2) * t - n) +
            (3 * t ^ 2 - 2 * (n + 2) * t + (3 * n - 2)) * (1 / n) +
            (3 * t - (n + 2)) * (1 / n) ^ 2 + (1 / n) ^ 3 := by ring
        _ = (Real.sqrt 5 - 1) + (4 - 5 * goldenRatio) * (1 / n) +
            (4 - 3 * goldenRatio) * (1 / n) ^ 2 + (1 / n) ^ 3 := by
            rw [hterm1, hterm2, hterm3]; ring
    rw [hexp]
    have hc1 : 4 - 5 * goldenRatio < 0 := by linarith [hphi_eq, hsq5_gt]
    have hc2 : 4 - 3 * goldenRatio < 0 := by linarith [hphi_eq, hsq5_gt]
    have hinv_cube : 0 < (1 / n) ^ 3 := by positivity
    nlinarith [hinv_le, hinv_sq_le, hc1, hc2, hinv_cube, hphi_eq, hsq5_gt]
  have h3 : dandPoly n (n - 1) = -1 := by
    unfold dandPoly; ring
  have h4 : 0 < dandPoly n (n - 1 + 1 / n) := by
    unfold dandPoly
    have hnum :
        (n - 1 + 1 / n) ^ 3 - (n + 2) * (n - 1 + 1 / n) ^ 2 +
          (3 * n - 2) * (n - 1 + 1 / n) - n =
        (n ^ 4 - 6 * n ^ 3 + 7 * n ^ 2 - 5 * n + 1) / n ^ 3 := by
      field_simp; ring
    rw [hnum]
    apply div_pos _ (by positivity)
    set m := n - 5
    have hm : 0 ≤ m := by dsimp [m]; linarith
    have hfac : n ^ 4 - 6 * n ^ 3 + 7 * n ^ 2 - 5 * n + 1 =
        m ^ 4 + 14 * m ^ 3 + 67 * m ^ 2 + 115 * m + 26 := by
      dsimp [m]; ring
    rw [hfac]
    positivity
  have hcont : Continuous (dandPoly n) := by
    unfold dandPoly; fun_prop
  have h5 : ∃ r ∈ Set.Ioo (2 - goldenRatio) (2 - goldenRatio + 1 / n), dandPoly n r = 0 := by
    have hlt : 2 - goldenRatio < 2 - goldenRatio + 1 / n := lt_add_of_pos_right _ (by positivity)
    have h0 : (0 : ℝ) ∈ Set.Ioo (dandPoly n (2 - goldenRatio))
        (dandPoly n (2 - goldenRatio + 1 / n)) := ⟨by linarith, h2⟩
    have himg := intermediate_value_Ioo hlt.le hcont.continuousOn h0
    exact himg
  have h6 : ∃ r ∈ Set.Ioo (n - 1) (n - 1 + 1 / n), dandPoly n r = 0 := by
    have hlt : n - 1 < n - 1 + 1 / n := lt_add_of_pos_right _ (by positivity)
    have h0 : (0 : ℝ) ∈ Set.Ioo (dandPoly n (n - 1)) (dandPoly n (n - 1 + 1 / n)) :=
      ⟨by linarith, h4⟩
    have himg := intermediate_value_Ioo hlt.le hcont.continuousOn h0
    exact himg
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end OMA.P_arxiv_2201_04225_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04225_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_arxiv_2201_04225_c2.prop_comp
  · exact fun n hn => OMA.P_arxiv_2201_04225_c2.fBound_strictAntiOn hn
  · exact fun n hn => OMA.P_arxiv_2201_04225_c2.gFun_props hn
  · exact OMA.P_arxiv_2201_04225_c2.thm_2_2
  · exact OMA.P_arxiv_2201_04225_c2.thm_2_3
  · exact ⟨OMA.P_arxiv_2201_04225_c2.lapEigAsc_zero_and_mono,
           OMA.P_arxiv_2201_04225_c2.lapEigAsc_compl_duality,
           OMA.P_arxiv_2201_04225_c2.lapEigAsc_mono_graph⟩
  · exact OMA.P_arxiv_2201_04225_c2.lem_twins
  · exact ⟨OMA.P_arxiv_2201_04225_c2.das_no_dom_edge,
           OMA.P_arxiv_2201_04225_c2.diam_le_two_bounds,
           OMA.P_arxiv_2201_04225_c2.diam_ge_four_compl,
           OMA.P_arxiv_2201_04225_c2.diam_ge_five_bounds⟩
  · exact OMA.P_arxiv_2201_04225_c2.lem_4equations
