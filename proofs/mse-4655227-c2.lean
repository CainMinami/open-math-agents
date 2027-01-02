import OMAStatements.S_mse_4655227_c2
import Mathlib

/-!
Proof of mse-4655227-c2. Source of the argument: the packing (lattice vectors, offset and dimers) is the one of
Theorem 1 of E. R. Chen, M. Engel, S. C. Glotzer, Dense crystalline dimer packings of regular tetrahedra,
Discrete Comput. Geom. 44 (2010), https://arxiv.org/abs/1001.0586, in coordinates multiplied by 320 (and then scaled
to edge length 1). The non-overlap is verified here by explicit integer separating planes: one of the three coordinate
functionals of the lattice for cells at distance at least two, a finite list of normals for the 27 nearest cells. The
density is obtained by counting translated cells in large balls.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace Tet


def vt : Fin 4 → Fin 4 → ℤ × ℤ × ℤ :=
  ![![(640, 640, 640), (640, -320, -320), (-320, 640, -320), (-320, -320, 640)],
    ![(-640, -640, -640), (640, -320, -320), (-320, 640, -320), (-320, -320, 640)],
    ![(-1472, -956, -644), (-1472, 4, 316), (-512, -956, 316), (-512, 4, -644)],
    ![(-192, 324, 636), (-1472, 4, 316), (-512, -956, 316), (-512, 4, -644)]]

def lat (l : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (768 * l.1 + 180 * l.2.1 + 1152 * l.2.2, 1152 * l.1 + 582 * l.2.1 + 72 * l.2.2,
    384 * l.1 + 1146 * l.2.1 + 720 * l.2.2)

def dt (n z : ℤ × ℤ × ℤ) : ℤ := n.1 * z.1 + n.2.1 * z.2.1 + n.2.2 * z.2.2

def normals : List (ℤ × ℤ × ℤ) :=
  [(-1, -1, -1), (1, 1, 1), (-5, 1, 1), (5, -1, -1), (-1, 5, -1), (1, -5, 1), (-1, 1, -1), (-1, -1, 5),
   (-1, -1, 1), (1, 1, -1), (-1, 1, 3), (1, -1, -3), (1, -1, 1), (1, 1, -5), (-1, 1, 1), (1, -1, -1),
   (-3, 1, -1), (1, 3, -1), (3, -1, 1), (-1, -3, 1)]

theorem near_check : ∀ x ∈ ([-1, 0, 1] : List ℤ), ∀ y ∈ ([-1, 0, 1] : List ℤ), ∀ z ∈ ([-1, 0, 1] : List ℤ),
    ∀ i j : Fin 4, (x = 0 ∧ y = 0 ∧ z = 0 ∧ i = j) ∨
      ∃ n ∈ normals, n ≠ 0 ∧ ∀ a b : Fin 4, dt n (vt i a) + dt n (lat (x, y, z)) ≤ dt n (vt j b) := by
  decide +kernel

theorem far_check : ∀ n ∈ ([(336528, 1190592, -657504), (-801792, 110592, 1271808), (1096704, -811008, 239616)] :
      List (ℤ × ℤ × ℤ)), ∀ i j a b : Fin 4, dt n (vt i a) ≤ dt n (vt j b) + 2 * 1377533952 := by
  decide +kernel

theorem dt_neg (n z : ℤ × ℤ × ℤ) : dt (-n) z = - dt n z := by
  simp only [dt, Prod.fst_neg, Prod.snd_neg]; ring

theorem dt_add (n z w : ℤ × ℤ × ℤ) : dt n (z + w) = dt n z + dt n w := by
  simp only [dt, Prod.fst_add, Prod.snd_add]; ring

theorem far_sep (n : ℤ × ℤ × ℤ) (hn0 : n ≠ 0)
    (hn : ∀ i j a b : Fin 4, dt n (vt i a) ≤ dt n (vt j b) + 2 * 1377533952)
    (l : ℤ × ℤ × ℤ) (x : ℤ) (hx : dt n (lat l) = 1377533952 * x) (h : x ≤ -2 ∨ 2 ≤ x) (i j : Fin 4) :
    ∃ n : ℤ × ℤ × ℤ, n ≠ 0 ∧ ∀ a b : Fin 4, dt n (vt i a) + dt n (lat l) ≤ dt n (vt j b) := by
  rcases h with h | h
  · refine ⟨n, hn0, fun a b => ?_⟩
    have := hn i j a b
    rw [hx]; omega
  · refine ⟨-n, neg_ne_zero.mpr hn0, fun a b => ?_⟩
    have := hn j i b a
    rw [dt_neg, dt_neg, dt_neg, hx]; omega

theorem sep_all (l : ℤ × ℤ × ℤ) (i j : Fin 4) (h : ¬ (l = 0 ∧ i = j)) :
    ∃ n : ℤ × ℤ × ℤ, n ≠ 0 ∧ ∀ a b : Fin 4, dt n (vt i a) + dt n (lat l) ≤ dt n (vt j b) := by
  obtain ⟨x, y, z⟩ := l
  by_cases hx : x ≤ -2 ∨ 2 ≤ x
  · exact far_sep (336528, 1190592, -657504) (by decide) (far_check _ (by simp)) _ x
      (by simp only [dt, lat]; ring) hx i j
  by_cases hy : y ≤ -2 ∨ 2 ≤ y
  · exact far_sep (-801792, 110592, 1271808) (by decide) (far_check _ (by simp)) _ y
      (by simp only [dt, lat]; ring) hy i j
  by_cases hz : z ≤ -2 ∨ 2 ≤ z
  · exact far_sep (1096704, -811008, 239616) (by decide) (far_check _ (by simp)) _ z
      (by simp only [dt, lat]; ring) hz i j
  have hx' : x ∈ ([-1, 0, 1] : List ℤ) := by simp; omega
  have hy' : y ∈ ([-1, 0, 1] : List ℤ) := by simp; omega
  have hz' : z ∈ ([-1, 0, 1] : List ℤ) := by simp; omega
  rcases near_check x hx' y hy' z hz' i j with ⟨h1, h2, h3, h4⟩ | ⟨n, -, hn⟩
  · exact absurd ⟨by rw [h1, h2, h3]; rfl, h4⟩ h
  · exact ⟨n, hn⟩

theorem disj_of_sep {A B : Set (EuclideanSpace ℝ (Fin 3))} (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) (hA : ∀ x ∈ A, f x ≤ c) (hB : ∀ x ∈ B, c ≤ f x) : Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have ho := f.isOpenMap_of_ne_zero hf _ (isOpen_interior (s := A))
  have hsub : f '' interior A ⊆ interior (Iic c) := by
    refine interior_maximal ?_ ho
    rintro _ ⟨y, hy, rfl⟩
    exact hA y (interior_subset hy)
  have h1 := hsub ⟨x, hxA, rfl⟩
  rw [interior_Iic] at h1
  exact absurd (hB x (interior_subset hxB)) (not_le.mpr h1)

noncomputable def sc : ℝ := (√1843200)⁻¹

theorem sc_pos : 0 < sc := by unfold sc; positivity

theorem sc_sq : sc ^ 2 * 1843200 = 1 := by
  unfold sc; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

noncomputable def Phi (z : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[sc * z.1, sc * z.2.1, sc * z.2.2]

theorem Phi_add (z w : ℤ × ℤ × ℤ) : Phi (z + w) = Phi z + Phi w := by
  ext k; fin_cases k <;> simp [Phi] <;> ring

noncomputable def fn (n : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (n.1 : ℝ) • EuclideanSpace.proj 0 + (n.2.1 : ℝ) • EuclideanSpace.proj 1 + (n.2.2 : ℝ) • EuclideanSpace.proj 2

theorem fn_Phi (n z : ℤ × ℤ × ℤ) : fn n (Phi z) = sc * (dt n z : ℤ) := by
  simp [fn, Phi, dt]; ring

theorem fn_ne (n : ℤ × ℤ × ℤ) (hn : n ≠ 0) : fn n ≠ 0 := by
  intro h
  apply hn
  have h0 := congrArg (fun f => f (EuclideanSpace.single 0 1)) h
  have h1 := congrArg (fun f => f (EuclideanSpace.single 1 1)) h
  have h2 := congrArg (fun f => f (EuclideanSpace.single 2 1)) h
  simp [fn] at h0 h1 h2
  ext <;> simp [h0, h1, h2]

/-- The tetrahedron with index `i` in the cell with index `l`. -/
noncomputable def tet (l : ℤ × ℤ × ℤ) (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (range fun a : Fin 4 => Phi (vt i a + lat l))

theorem tet_disj (l l' : ℤ × ℤ × ℤ) (i j : Fin 4) (h : ¬ (l = l' ∧ i = j)) :
    Disjoint (interior (tet l i)) (interior (tet l' j)) := by
  obtain ⟨n, hn, hs⟩ := sep_all (l - l') i j (fun H => h ⟨sub_eq_zero.mp H.1, H.2⟩)
  have hs' : ∀ a b : Fin 4, fn n (Phi (vt i a + lat l)) ≤ fn n (Phi (vt j b + lat l')) := by
    intro a b
    rw [fn_Phi, fn_Phi]
    refine mul_le_mul_of_nonneg_left ?_ sc_pos.le
    have h1 := hs a b
    have h2 : dt n (lat (l - l')) = dt n (lat l) - dt n (lat l') := by
      simp only [dt, lat, Prod.fst_sub, Prod.snd_sub]; ring
    rw [h2] at h1
    rw [dt_add, dt_add]
    exact_mod_cast (by linarith : dt n (vt i a) + dt n (lat l) ≤ dt n (vt j b) + dt n (lat l'))
  obtain ⟨a0, ha0⟩ := Finite.exists_max fun a : Fin 4 => fn n (Phi (vt i a + lat l))
  refine disj_of_sep (fn n) (fn_ne n hn) (fn n (Phi (vt i a0 + lat l))) ?_ ?_
  · have : tet l i ⊆ {x | fn n x ≤ fn n (Phi (vt i a0 + lat l))} := by
      refine convexHull_min ?_ (convex_halfSpace_le (fn n).toLinearMap.isLinear _)
      rintro _ ⟨a, rfl⟩; exact ha0 a
    exact fun x hx => this hx
  · have : tet l' j ⊆ {x | fn n (Phi (vt i a0 + lat l)) ≤ fn n x} := by
      refine convexHull_min ?_ (convex_halfSpace_ge (fn n).toLinearMap.isLinear _)
      rintro _ ⟨b, rfl⟩; exact hs' a0 b
    exact fun x hx => this hx

theorem edge_check : ∀ i a b : Fin 4, a ≠ b →
    ((vt i a).1 - (vt i b).1) ^ 2 + ((vt i a).2.1 - (vt i b).2.1) ^ 2 + ((vt i a).2.2 - (vt i b).2.2) ^ 2
      = 1843200 := by
  decide +kernel

theorem tet_edge (l : ℤ × ℤ × ℤ) (i a b : Fin 4) (h : a ≠ b) :
    dist (Phi (vt i a + lat l)) (Phi (vt i b + lat l)) = 1 := by
  have h1 := edge_check i a b h
  have h2 : (((vt i a).1 : ℝ) - (vt i b).1) ^ 2 + (((vt i a).2.1 : ℝ) - (vt i b).2.1) ^ 2
      + (((vt i a).2.2 : ℝ) - (vt i b).2.2) ^ 2 = 1843200 := by exact_mod_cast h1
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, Phi]
  simp
  linear_combination sc ^ 2 * h2 + sc_sq



theorem count_upper {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3))) (C : ℝ)
    (hA : A ⊆ Metric.closedBall 0 C)
    (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hfin : {i | u i ∈ Metric.ball x R}.Finite) :
    volume.real ((⋃ i, u i +ᵥ A) ∩ Metric.ball x (R - C)) ≤ hfin.toFinset.card * volume.real A := by
  have hAf : volume A ≠ ⊤ := ((measure_mono hA).trans_lt measure_closedBall_lt_top).ne
  have hsub : (⋃ i, u i +ᵥ A) ∩ Metric.ball x (R - C) ⊆ ⋃ i ∈ hfin.toFinset, u i +ᵥ A := by
    rintro y ⟨hy, hyb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    refine mem_iUnion₂.mpr ⟨i, ?_, hi⟩
    obtain ⟨a, ha, rfl⟩ := hi
    rw [Set.Finite.mem_toFinset]
    have h1 := hA ha
    rw [mem_closedBall_zero_iff] at h1
    simp only [vadd_eq_add, Metric.mem_ball, dist_eq_norm, mem_ofPred_eq] at hyb ⊢
    have h2 : ‖u i - x‖ ≤ ‖u i + a - x‖ + ‖a‖ := by
      have := norm_sub_le (u i + a - x) a
      rwa [show u i + a - x - a = u i - x by abel] at this
    linarith
  calc _ ≤ volume.real (⋃ i ∈ hfin.toFinset, u i +ᵥ A) := by
        refine measureReal_mono hsub ?_
        refine ((measure_biUnion_finset_le _ _).trans_lt ?_).ne
        refine ENNReal.sum_lt_top.mpr fun i _ => ?_
        rw [measure_vadd]; exact lt_top_iff_ne_top.mpr hAf
    _ ≤ ∑ i ∈ hfin.toFinset, volume.real (u i +ᵥ A) := measureReal_biUnion_finset_le _ _
    _ = _ := by simp [measureReal_def, measure_vadd]

theorem count_lower {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3))) (C : ℝ)
    (hA : A ⊆ Metric.closedBall 0 C) (hAm : MeasurableSet A)
    (hdis : Pairwise (Function.onFun (AEDisjoint volume) fun i => u i +ᵥ A))
    (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hfin : {i | u i ∈ Metric.ball x R}.Finite) :
    hfin.toFinset.card * volume.real A ≤ volume.real ((⋃ i, u i +ᵥ A) ∩ Metric.ball x (R + C)) := by
  have hAf : volume A ≠ ⊤ := ((measure_mono hA).trans_lt measure_closedBall_lt_top).ne
  have hsub : (⋃ i ∈ hfin.toFinset, u i +ᵥ A) ⊆ (⋃ i, u i +ᵥ A) ∩ Metric.ball x (R + C) := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hy
    refine ⟨mem_iUnion.mpr ⟨i, hiy⟩, ?_⟩
    obtain ⟨a, ha, rfl⟩ := hiy
    rw [Set.Finite.mem_toFinset] at hi
    have h1 := hA ha
    rw [mem_closedBall_zero_iff] at h1
    simp only [vadd_eq_add, Metric.mem_ball, dist_eq_norm, mem_ofPred_eq] at hi ⊢
    have h2 : ‖u i + a - x‖ ≤ ‖u i - x‖ + ‖a‖ := by
      have := norm_add_le (u i - x) a
      rwa [show u i - x + a = u i + a - x by abel] at this
    linarith
  calc _ = ∑ i ∈ hfin.toFinset, volume.real (u i +ᵥ A) := by simp [measureReal_def, measure_vadd]
    _ = volume.real (⋃ i ∈ hfin.toFinset, u i +ᵥ A) := by
        refine (measureReal_biUnion_finset₀ (fun i _ j _ hij => hdis hij) ?_ ?_).symm
        · exact fun i _ => (hAm.const_vadd _).nullMeasurableSet
        · intro i _; rw [measure_vadd]; exact hAf
    _ ≤ _ := measureReal_mono hsub ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

theorem density_abs {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (D F : Set (EuclideanSpace ℝ (Fin 3))) (C : ℝ)
    (hD : D ⊆ Metric.closedBall 0 C) (hF : F ⊆ Metric.closedBall 0 C)
    (hDm : MeasurableSet D) (hFm : MeasurableSet F)
    (hDdis : Pairwise (Function.onFun (AEDisjoint volume) fun i => u i +ᵥ D))
    (hFdis : Pairwise (Function.onFun (AEDisjoint volume) fun i => u i +ᵥ F))
    (hcov : (⋃ i, u i +ᵥ D) = univ)
    (hfin : ∀ x R, {i | u i ∈ Metric.ball x R}.Finite) (hV : 0 < volume.real D)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun R : ℝ => volume.real ((⋃ i, u i +ᵥ F) ∩ Metric.ball x R) / volume.real (Metric.ball x R))
      atTop (𝓝 (volume.real F / volume.real D)) := by
  set β : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) with hβ
  have hβpos : 0 < β := by
    rw [hβ, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hball : ∀ R : ℝ, 0 ≤ R → volume.real (Metric.ball x R) = R ^ 3 * β := by
    intro R hR
    rw [measureReal_def, Measure.addHaar_ball _ _ hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [hβ, measureReal_def]
  set V := volume.real D
  set m := volume.real F
  have hm : 0 ≤ m := measureReal_nonneg
  have key1 : ∀ R : ℝ, 2 * C ≤ R → m / V * ((R - 2 * C) ^ 3 * β) ≤
      volume.real ((⋃ i, u i +ᵥ F) ∩ Metric.ball x R) := by
    intro R hR
    have h1 := count_upper u D C hD x (R - C) (hfin _ _)
    have h2 := count_lower u F C hF hFm hFdis x (R - C) (hfin _ _)
    rw [hcov, univ_inter, show R - C - C = R - 2 * C by ring, hball _ (by linarith)] at h1
    rw [show R - C + C = R by ring] at h2
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hV]
    calc _ ≤ m * (_ * V) := mul_le_mul_of_nonneg_left h1 hm
      _ = _ := by ring
  have key2 : ∀ R : ℝ, 0 ≤ R → 0 ≤ C → volume.real ((⋃ i, u i +ᵥ F) ∩ Metric.ball x R) ≤
      m / V * ((R + 2 * C) ^ 3 * β) := by
    intro R hR hC
    have h1 := count_lower u D C hD hDm hDdis x (R + C) (hfin _ _)
    have h2 := count_upper u F C hF x (R + C) (hfin _ _)
    rw [hcov, univ_inter, show R + C + C = R + 2 * C by ring, hball _ (by linarith)] at h1
    rw [show R + C - C = R by ring] at h2
    refine le_trans h2 ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    calc _ = m * (_ * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hm
  have hC : 0 ≤ C := by
    by_contra hC
    rw [Metric.closedBall_eq_empty.mpr (not_le.mp hC), subset_empty_iff] at hD
    simp [V, hD] at hV
  have lim : ∀ c : ℝ, Tendsto (fun R : ℝ => m / V * (1 + c / R) ^ 3) atTop (𝓝 (m / V)) := by
    intro c
    have h1 : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := ((h1.const_add 1).pow 3).const_mul (m / V)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-(2 * C))) (lim (2 * C)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * C), eventually_gt_atTop 0] with R hR hR0
    rw [hball R hR0.le, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (key1 R hR)
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with R hR0
    rw [hball R hR0.le, div_le_iff₀ (by positivity)]
    refine le_trans (key2 R hR0.le hC) (le_of_eq ?_)
    field_simp



theorem simplex_meas (n : ℕ) (t : ℝ) : MeasurableSet {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t} := by
  refine MeasurableSet.inter ?_ ?_
  · have : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext; simp
    change MeasurableSet {x : Fin n → ℝ | ∀ i, 0 ≤ x i}
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const

theorem vol_simplex (n : ℕ) : ∀ t : ℝ, 0 ≤ t →
    volume {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t} = ENNReal.ofReal (t ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro t ht
    have : {x : Fin 0 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t} = univ := by ext; simp [ht]
    rw [this]; simp [volume_pi]
  | succ n ih =>
    intro t ht
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← mp.measure_preimage (simplex_meas _ _).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply (mp.measurable (simplex_meas _ _))]
    have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹'
        {x : Fin (n + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t})) =
        (Icc 0 t).indicator (fun x => ENNReal.ofReal ((t - x) ^ n / n.factorial)) x := by
      intro x
      by_cases hx : x ∈ Icc 0 t
      · rw [indicator_of_mem hx, ← ih (t - x) (by linarith [hx.2])]
        congr 1
        ext y
        simp [MeasurableEquiv.piFinSuccAbove, Fin.forall_fin_succ, Fin.sum_univ_succ, hx.1, le_sub_iff_add_le']
      · rw [indicator_of_notMem hx]
        convert measure_empty (μ := (volume : Measure (Fin n → ℝ)))
        ext y
        simp only [MeasurableEquiv.piFinSuccAbove, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        simp [Fin.forall_fin_succ, Fin.sum_univ_succ] at h1 h2
        have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => h1.2 i
        exact hx ⟨h1.1, by linarith⟩
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ n / (n.factorial : ℝ)) t]
      simp [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      field_simp
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have : 0 ≤ t - x := by linarith [hx.2]
      positivity

noncomputable abbrev b0 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem hull_std : convexHull ℝ (range (Fin.cons 0 b0 : Fin 4 → EuclideanSpace ℝ (Fin 3))) =
    (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) ⁻¹' {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  apply subset_antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨a, rfl⟩
      refine Fin.cases ?_ (fun k => ?_) a
      · simp
      · simp only [Fin.cons_succ, mem_preimage, mem_ofPred_eq]
        refine ⟨fun i => ?_, ?_⟩
        · simp; split_ifs <;> norm_num
        · simp
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := hx.1 i; have h2 := hy.1 i
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        positivity
      · have h1 := hx.2; have h2 := hy.2
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        nlinarith
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    have := (convex_convexHull ℝ (range (Fin.cons 0 b0 : Fin 4 → EuclideanSpace ℝ (Fin 3)))).sum_mem
      (t := Finset.univ) (w := (Fin.cons (1 - ∑ i, x.ofLp i) x.ofLp : Fin 4 → ℝ))
      (z := (Fin.cons 0 b0 : Fin 4 → EuclideanSpace ℝ (Fin 3))) ?_ ?_ ?_
    · convert this
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, smul_zero, zero_add, Fin.cons_succ]
      conv_lhs => rw [← b0.sum_repr x]
      simp
    · intro i _
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Fin.cons_zero]; linarith
      · simpa using h1 k
    · rw [Fin.sum_univ_succ]; simp
    · intro i _; exact subset_convexHull _ _ ⟨i, rfl⟩

theorem vol_std : volume.real (convexHull ℝ (range (Fin.cons 0 b0 : Fin 4 → EuclideanSpace ℝ (Fin 3)))) = 1 / 6 := by
  rw [hull_std, measureReal_def,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage (simplex_meas 3 1).nullMeasurableSet,
    vol_simplex 3 1 zero_le_one, ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

theorem vol_hull (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    volume.real (convexHull ℝ (range v)) = |b0.det fun k : Fin 3 => v k.succ - v 0| / 6 := by
  set M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := b0.constr ℝ fun k : Fin 3 => v k.succ - v 0
    with hM
  have hMb : ∀ k, M (b0 k) = v k.succ - v 0 := fun k => by rw [hM, Module.Basis.constr_basis]
  have hdet : b0.det (fun k : Fin 3 => v k.succ - v 0) = LinearMap.det M := by
    have h := b0.det_comp M b0
    rw [b0.det_self, mul_one] at h
    rw [← h]; congr 1; ext1 k; exact (hMb k).symm
  have himg : convexHull ℝ (range v) =
      v 0 +ᵥ (M '' convexHull ℝ (range (Fin.cons 0 b0 : Fin 4 → EuclideanSpace ℝ (Fin 3)))) := by
    rw [M.isLinear.image_convexHull, ← convexHull_vadd]
    congr 1
    rw [← range_comp, ← image_vadd, ← range_comp]
    congr 1
    ext1 a
    refine Fin.cases ?_ (fun k => ?_) a
    · simp
    · simp only [Function.comp, Fin.cons_succ]; rw [hMb]; simp
  rw [himg, hdet, measureReal_def, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, vol_std]
  ring

theorem vol_D0 : volume.real (ZSpan.fundamentalDomain b0) = 1 := by
  rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b0 volume)]
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
  simp only [b0, OrthonormalBasis.coe_toBasis]
  rw [this]; simp


theorem Phi_sub (z w : ℤ × ℤ × ℤ) : Phi (z - w) = Phi z - Phi w := by
  ext k; fin_cases k <;> simp [Phi] <;> ring

def idet (z w t : ℤ × ℤ × ℤ) : ℤ :=
  z.1 * (w.2.1 * t.2.2 - w.2.2 * t.2.1) - w.1 * (z.2.1 * t.2.2 - z.2.2 * t.2.1)
    + t.1 * (z.2.1 * w.2.2 - z.2.2 * w.2.1)

theorem det_Phi (z : Fin 3 → ℤ × ℤ × ℤ) :
    b0.det (fun k => Phi (z k)) = sc ^ 3 * (idet (z 0) (z 1) (z 2) : ℤ) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, Phi, idet]
  ring

theorem lat_zero : lat 0 = 0 := by decide

theorem tet_vadd (l : ℤ × ℤ × ℤ) (i : Fin 4) : tet l i = Phi (lat l) +ᵥ tet 0 i := by
  unfold tet
  rw [← convexHull_vadd, ← image_vadd, ← range_comp]
  congr 2
  ext1 a
  simp only [Function.comp, lat_zero, add_zero, vadd_eq_add]
  rw [Phi_add, add_comm]

theorem idet_check : ∀ i : Fin 4,
    |idet (vt i 1 - vt i 0) (vt i 2 - vt i 0) (vt i 3 - vt i 0)| = 1769472000 := by
  decide +kernel

theorem vol_tet (i : Fin 4) : volume.real (tet 0 i) = sc ^ 3 * 1769472000 / 6 := by
  have h0 : (fun k : Fin 3 => Phi (vt i k.succ + lat 0) - Phi (vt i 0 + lat 0)) =
      fun k : Fin 3 => Phi ((fun k : Fin 3 => vt i k.succ - vt i 0) k) := by
    ext1 k; simp only [lat_zero, add_zero]; rw [Phi_sub]
  have h1 := idet_check i
  have h2 : |((idet (vt i 1 - vt i 0) (vt i 2 - vt i 0) (vt i 3 - vt i 0) : ℤ) : ℝ)| = 1769472000 := by
    rw [← Int.cast_abs, h1]; norm_num
  unfold tet
  rw [vol_hull, h0, det_Phi, abs_mul, abs_of_pos (pow_pos sc_pos 3)]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl, h2]

theorem tet_compact (l : ℤ × ℤ × ℤ) (i : Fin 4) : IsCompact (tet l i) :=
  (finite_range _).isCompact_convexHull (𝕜 := ℝ)

theorem tet_ae (l l' : ℤ × ℤ × ℤ) (i j : Fin 4) (h : ¬ (l = l' ∧ i = j)) :
    AEDisjoint volume (tet l i) (tet l' j) := by
  have hd := tet_disj l l' i j h
  have f1 : volume (frontier (tet l i)) = 0 := (convex_convexHull ℝ _).addHaar_frontier volume
  have f2 : volume (frontier (tet l' j)) = 0 := (convex_convexHull ℝ _).addHaar_frontier volume
  refine measure_mono_null ?_ (measure_union_null f1 f2)
  rintro x ⟨hx1, hx2⟩
  by_cases h1 : x ∈ interior (tet l i)
  · refine Or.inr ⟨subset_closure hx2, fun h2 => ?_⟩
    exact Set.disjoint_left.mp hd h1 h2
  · exact Or.inl ⟨subset_closure hx1, h1⟩

def gz : Fin 3 → ℤ × ℤ × ℤ := ![(768, 1152, 384), (180, 582, 1146), (1152, 72, 720)]

theorem gdet : b0.det (fun k => Phi (gz k)) = sc ^ 3 * 1377533952 := by
  rw [det_Phi, show idet (gz 0) (gz 1) (gz 2) = 1377533952 by decide +kernel]
  norm_num

theorem gunit : IsUnit (b0.det (fun k => Phi (gz k))) := by
  rw [gdet, isUnit_iff_ne_zero]
  have := sc_pos
  positivity

noncomputable def bb : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Module.Basis.mk (b0.is_basis_iff_det.mpr gunit).1 (b0.is_basis_iff_det.mpr gunit).2.ge

theorem bb_apply (k : Fin 3) : bb k = Phi (gz k) := by simp [bb]

theorem bb_coe : (bb : Fin 3 → EuclideanSpace ℝ (Fin 3)) = fun k => Phi (gz k) := by ext1 k; exact bb_apply k

def cf (l : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![l.1, l.2.1, l.2.2]

theorem cf_inj : Function.Injective cf := by
  intro l l' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [cf] at h0 h1 h2
  ext <;> assumption

theorem u_eq (l : ℤ × ℤ × ℤ) : Phi (lat l) = ∑ k, (cf l k : ℝ) • bb k := by
  rw [Fin.sum_univ_three, bb_apply, bb_apply, bb_apply]
  ext k
  fin_cases k <;> simp [Phi, lat, gz, cf] <;> ring

theorem u_repr (l : ℤ × ℤ × ℤ) (k : Fin 3) : bb.repr (Phi (lat l)) k = cf l k := by
  rw [u_eq, bb.repr_sum_self]

theorem D_disj : Pairwise (Function.onFun (AEDisjoint volume)
    fun l => Phi (lat l) +ᵥ ZSpan.fundamentalDomain bb) := by
  intro l l' hl
  refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
  rintro y ⟨d, hd, hy⟩ ⟨d', hd', hy'⟩
  apply hl
  apply cf_inj
  ext1 k
  rw [ZSpan.mem_fundamentalDomain] at hd hd'
  have h1 := hd k
  have h2 := hd' k
  have h3 : bb.repr y k = cf l k + bb.repr d k := by rw [← hy]; simp [u_repr]
  have h4 : bb.repr y k = cf l' k + bb.repr d' k := by rw [← hy']; simp [u_repr]
  have h5 : ⌊bb.repr y k⌋ = cf l k := by rw [Int.floor_eq_iff, h3]; constructor <;> linarith [h1.1, h1.2]
  have h6 : ⌊bb.repr y k⌋ = cf l' k := by rw [Int.floor_eq_iff, h4]; constructor <;> linarith [h2.1, h2.2]
  rw [← h5, h6]

theorem D_cov : (⋃ l, Phi (lat l) +ᵥ ZSpan.fundamentalDomain bb) = univ := by
  refine eq_univ_of_forall fun y => ?_
  refine mem_iUnion.mpr ⟨(⌊bb.repr y 0⌋, ⌊bb.repr y 1⌋, ⌊bb.repr y 2⌋), ?_⟩
  rw [mem_vadd_set_iff_neg_vadd_mem, ZSpan.mem_fundamentalDomain]
  intro k
  rw [vadd_eq_add, map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply, u_repr]
  have h1 := Int.floor_le (bb.repr y k)
  have h2 := Int.lt_floor_add_one (bb.repr y k)
  have h3 : (cf (⌊bb.repr y 0⌋, ⌊bb.repr y 1⌋, ⌊bb.repr y 2⌋) k : ℝ) = ⌊bb.repr y k⌋ := by
    fin_cases k <;> rfl
  rw [h3]
  constructor <;> linarith

theorem D_vol : volume.real (ZSpan.fundamentalDomain bb) = sc ^ 3 * 1377533952 := by
  rw [ZSpan.measureReal_fundamentalDomain bb volume b0, vol_D0, bb_coe, gdet, mul_one, abs_of_pos]
  have := sc_pos
  positivity

theorem u_inj : Function.Injective fun l => Phi (lat l) := by
  intro l l' h
  apply cf_inj
  ext1 k
  have h1 := u_repr l k
  have h2 := u_repr l' k
  have h3 : Phi (lat l) = Phi (lat l') := h
  rw [h3, h2] at h1
  exact_mod_cast h1.symm

theorem u_fin (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ) : {l | Phi (lat l) ∈ Metric.ball x R}.Finite := by
  have h := ZSpan.setFinite_inter bb (Metric.isBounded_ball (x := x) (r := R))
  refine (h.preimage (u_inj.injOn)).subset ?_
  intro l hl
  refine ⟨hl, ?_⟩
  change Phi (lat l) ∈ Submodule.span ℤ (range bb)
  rw [u_eq]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The four tetrahedra of one cell. -/
noncomputable def cell : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, tet 0 i

theorem cell_vadd (l : ℤ × ℤ × ℤ) : Phi (lat l) +ᵥ cell = ⋃ i, tet l i := by
  unfold cell
  rw [vadd_set_iUnion]
  exact iUnion_congr fun i => (tet_vadd l i).symm

theorem cell_vol : volume.real cell = 4 * (sc ^ 3 * 1769472000 / 6) := by
  have h : cell = ⋃ i ∈ (Finset.univ : Finset (Fin 4)), tet 0 i := by simp [cell]
  rw [h, measureReal_biUnion_finset₀ (fun i _ j _ hij => tet_ae 0 0 i j fun H => hij H.2)
    (fun i _ => (tet_compact 0 i).measurableSet.nullMeasurableSet) (fun i _ => (tet_compact 0 i).measure_lt_top.ne)]
  simp [vol_tet]

theorem cell_disj : Pairwise (Function.onFun (AEDisjoint volume) fun l => Phi (lat l) +ᵥ cell) := by
  intro l l' hl
  change AEDisjoint volume (Phi (lat l) +ᵥ cell) (Phi (lat l') +ᵥ cell)
  rw [cell_vadd, cell_vadd]
  rw [AEDisjoint.iUnion_left_iff]
  intro i
  rw [AEDisjoint.iUnion_right_iff]
  intro j
  exact tet_ae l l' i j fun H => hl H.1

theorem cell_compact : IsCompact cell := isCompact_iUnion fun i => tet_compact 0 i

theorem density_final (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun R : ℝ => volume.real ((⋃ l, Phi (lat l) +ᵥ cell) ∩ Metric.ball x R) / volume.real (Metric.ball x R))
      atTop (𝓝 (4000 / 4671)) := by
  obtain ⟨C, hC⟩ := ((ZSpan.fundamentalDomain_isBounded bb).union cell_compact.isBounded).subset_closedBall 0
  have hs := sc_pos
  have h := density_abs (fun l => Phi (lat l)) (ZSpan.fundamentalDomain bb) cell C
    (subset_union_left.trans hC) (subset_union_right.trans hC) (ZSpan.fundamentalDomain_measurableSet bb)
    cell_compact.measurableSet D_disj cell_disj D_cov u_fin (by rw [D_vol]; positivity) x
  rw [D_vol, cell_vol] at h
  convert h using 2
  field_simp
  norm_num


end Tet

open Tet in
theorem OMA.solution : type_of% @OMA.S_mse_4655227_c2.main := by
  refine ⟨range fun p : (ℤ × ℤ × ℤ) × Fin 4 => tet p.1 p.2, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨⟨l, i⟩, rfl⟩
    exact ⟨fun a => Phi (vt i a + lat l), fun a b hab => tet_edge l i a b hab, rfl⟩
  · rintro _ ⟨⟨l, i⟩, rfl⟩ _ ⟨⟨l', j⟩, rfl⟩ hne
    refine tet_disj l l' i j ?_
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  · intro x
    have hU : ⋃₀ (range fun p : (ℤ × ℤ × ℤ) × Fin 4 => tet p.1 p.2) = ⋃ l, Phi (lat l) +ᵥ cell := by
      rw [sUnion_range, iUnion_prod']
      exact iUnion_congr fun l => (cell_vadd l).symm
    rw [hU]
    exact density_final x
